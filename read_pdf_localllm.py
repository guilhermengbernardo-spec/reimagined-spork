import os
import gc
import json
import threading
import tkinter as tk
from tkinter import ttk, filedialog, messagebox
import pandas as pd
from pdf2image import convert_from_path
import pytesseract
import torch
from transformers import Qwen2_5_VLForConditionalGeneration, AutoProcessor
from openai import OpenAI
import winsound
import cv2
import numpy as np
import re
import queue
import traceback

# ----------- CONFIGURATION ----------- #
FOLDER = r"D:\Documentos\aipdf.test"
MODEL_PATH = "Qwen/Qwen2.5-VL-3B-Instruct"
DEVICE = "cpu"
MAX_TOKENS = 1000
pytesseract.pytesseract.tesseract_cmd = r"C:\Program Files\Tesseract-OCR\tesseract.exe"
OPENAI_MODEL = "gpt-4o-mini"
client = OpenAI(api_key=os.getenv("OPENAI_API_KEY"))

# ----------- GLOBALS ----------- #
cancelled = False
mode = None
debug_log = []
debug_window = None
debug_window_text = None
pause_event = threading.Event()
pause_event.set()
test_mode = False
skipped_pages = []
MIN_CHARS = 100
KEYWORDS = ["Data", "Descritivo", "Débito", "Crédito", "Saldo"]
selected_input_files = []
selected_excel_file = ""
excel_choice_var = None

# ----------- THREAD-SAFE DEBUGGING UTILITY ----------- #
debug_queue = queue.Queue()
_debug_window = None
_debug_window_text = None
_status_label = None


def append_debug(msg, msg_type="info"):
    """Queue debug messages thread-safely."""
    debug_queue.put((msg, msg_type))


def _process_debug_queue(root):
    """Process messages from the queue in the main Tk thread."""
    while not debug_queue.empty():
        msg, msg_type = debug_queue.get()
        _append_line(msg, msg_type)
    if _debug_window and _debug_window.winfo_exists():
        root.after(100, lambda: _process_debug_queue(root))


def _append_line(msg, msg_type="info"):
    """Append debug message to the window. Must run in main Tk thread."""
    if _debug_window_text and _debug_window_text.winfo_exists():
        color = {"info": "lightblue", "warning": "orange", "error": "red"}.get(msg_type, "white")
        _debug_window_text.config(state="normal")
        _debug_window_text.insert(tk.END, msg + "\n", msg_type)
        _debug_window_text.tag_config(msg_type, foreground=color)
        _debug_window_text.see(tk.END)

        line_number = int(_debug_window_text.index("end-1c").split('.')[0])
        start_index = f"{line_number}.0"
        end_index = f"{line_number}.end"
        tag_name = f"line_{line_number}"
        _debug_window_text.tag_add(tag_name, start_index, end_index)

        def on_enter(event, tn=tag_name):
            _debug_window_text.tag_config(tn, background="#333333")

        def on_leave(event, tn=tag_name):
            _debug_window_text.tag_config(tn, background="")

        def on_click(event, start=start_index, end=end_index):
            line_text = _debug_window_text.get(start, end)
            _debug_window_text.clipboard_clear()
            _debug_window_text.clipboard_append(line_text)
            if _status_label:
                _status_label.config(text="Copied line!")
                _debug_window_text.after(1000, lambda: _status_label.config(text=""))

        _debug_window_text.tag_bind(tag_name, "<Enter>", on_enter)
        _debug_window_text.tag_bind(tag_name, "<Leave>", on_leave)
        _debug_window_text.tag_bind(tag_name, "<Button-1>", on_click)
        _debug_window_text.config(state="disabled")


def open_debug_window(root):
    """Opens the debug window and starts queue processing."""
    global _debug_window, _debug_window_text, _status_label
    if _debug_window and _debug_window.winfo_exists():
        _debug_window.lift()
        return

    _debug_window = tk.Toplevel(root)
    _debug_window.title("Debug Output")
    _debug_window.geometry("700x500+700+100")
    _debug_window.configure(bg="#1e1e1e")

    _debug_window_text = tk.Text(_debug_window, state="disabled", bg="#1e1e1e", fg="white", wrap=tk.WORD)
    _debug_window_text.pack(fill="both", expand=True)

    _status_label = tk.Label(_debug_window, text="", bg="#1e1e1e", fg="lightgreen", font=("Arial", 10, "bold"))
    _status_label.pack(side="bottom", pady=5)

    button_frame = tk.Frame(_debug_window, bg="#1e1e1e")
    button_frame.pack(fill="x", pady=5)

    def copy_all():
        all_text = _debug_window_text.get("1.0", tk.END)
        _debug_window_text.clipboard_clear()
        _debug_window_text.clipboard_append(all_text)
        _status_label.config(text="Copied all!")
        _debug_window_text.after(1000, lambda: _status_label.config(text=""))

    tk.Button(button_frame, text="Copy All", command=copy_all, width=20).pack(side="left", padx=5)

    _process_debug_queue(_debug_window)


# ----------- FILE PROCESSING UTILITIES ----------- #
def preprocess_image(image):
    cv_image = cv2.cvtColor(np.array(image), cv2.COLOR_RGB2BGR)
    gray = cv2.cvtColor(cv_image, cv2.COLOR_BGR2GRAY)
    _, thresh = cv2.threshold(gray, 150, 255, cv2.THRESH_BINARY)
    return thresh


def preprocess_ocr_text(raw_text):
    text = raw_text.replace('\r\n', '\n').replace('\r', '\n')
    text = ''.join(c for c in text if c.isprintable() or c == '\n')
    text = text.replace("Depdsitosa0rdem", "Depósitos a Ordem")
    text = text.replace("DepdsitosPoupanca", "Depósitos Poupança")
    text = text.replace("0utrasAplicag6esFinanceiras", "Outras Aplicações Financeiras")
    text = text.replace("T0TAL", "TOTAL")
    text = text.replace("SALD0ANTERI0R", "SALDO ANTERIOR")
    text = text.replace("SALD0C0NTABILISTIC0", "SALDO CONTABILISTICO")
    return text


def parse_json_safely(raw_text):
    try:
        json_match = re.search(r'(\{.*\}|\[.*\])', raw_text, re.DOTALL)
        if json_match:
            json_string = json_match.group(0)
            data = json.loads(json_string)

            if isinstance(data, dict) and "transactions" in data:
                transactions = data["transactions"]
            elif isinstance(data, list):
                transactions = data
            else:
                return []

            filtered_transactions = []
            for tx in transactions:
                desc = tx.get('Description', '').upper()
                if not any(keyword in desc for keyword in ["SALDO", "TOTAL", "APLICACAO", "DEPOSITOS", "MOVIMENTOS"]):
                    filtered_transactions.append(tx)
            return filtered_transactions

        return []
    except json.JSONDecodeError:
        append_debug(f"Failed to decode JSON from: {raw_text}", "error")
        return []
    except Exception as e:
        append_debug(f"An unexpected error occurred during parsing: {e}", "error")
        return []


# ----------- MAIN PROCESSING THREAD ----------- #
def process_files(data_to_pass):
    global cancelled, skipped_pages
    skipped_pages = []

    update_ui_callback = data_to_pass['update_ui_callback']
    progress_var = data_to_pass['progress_var']
    root = data_to_pass['root']
    total_pages = data_to_pass['total_pages']
    excel_choice = data_to_pass['excel_choice_var'].get()
    selected_excel = data_to_pass['selected_excel_file']

    output_file = selected_excel if excel_choice == "append" else os.path.join(FOLDER, "transactions_output.xlsx")

    if excel_choice == "new":
        if not os.path.exists(output_file):
            pd.DataFrame(columns=["File", "Page/Sheet", "Date", "Description", "Debit", "Credit", "Balance"]).to_excel(
                output_file, index=False)
        root.after(0, lambda: update_ui_callback(f"✅ New Excel will be created at {output_file}"))
    elif not selected_excel:
        append_debug("No Excel file selected for append mode.", "error")
        root.after(0, lambda: update_ui_callback("❌ No Excel file selected to append. Cancelled."))
        return
    else:
        root.after(0, lambda: update_ui_callback(f"✅ Appending to existing Excel: {output_file}"))

    if mode == "local":
        root.after(0, lambda: update_ui_callback("Loading Qwen2.5-VL-3B model (CPU)..."))
        append_debug("Loading local model...", "info")
        try:
            model = Qwen2_5_VLForConditionalGeneration.from_pretrained(MODEL_PATH, dtype=torch.float32)
            processor = AutoProcessor.from_pretrained(MODEL_PATH)
            root.after(0, lambda: update_ui_callback("✅ Model loaded successfully!\n"))
            append_debug("Local model loaded successfully", "info")
        except Exception as e:
            append_debug(f"Model loading failed: {e}\n{traceback.format_exc()}", "error")
            return

    processed_count = 0
    for filepath in selected_input_files:
        if cancelled: break
        fname = os.path.basename(filepath)
        root.after(0, lambda f=fname: update_ui_callback(f"\nProcessing {f}..."))
        append_debug(f"Processing {fname}", "info")

        ext = os.path.splitext(fname)[1].lower()
        if ext == ".pdf":
            try:
                pages = convert_from_path(filepath)
            except Exception as e:
                append_debug(f"Failed to open PDF {fname}: {e}", "error")
                processed_count += 1
                root.after(0, lambda pc=processed_count: progress_var.set(int((pc / total_pages) * 100)))
                continue

            for i, page in enumerate(pages):
                if cancelled: break
                pause_event.wait()

                processed_page = preprocess_image(page)
                best_text = ""
                for psm in [6, 4, 11]:
                    try:
                        page_text = pytesseract.image_to_string(processed_page, config=f'--oem 1 --psm {psm}')
                        page_text = preprocess_ocr_text(page_text)
                        if len(page_text) > len(best_text):
                            best_text = page_text
                    except Exception as e:
                        append_debug(f"OCR failed page {i + 1} PSM {psm}: {e}", "warning")

                if len(best_text.strip()) < MIN_CHARS or not any(k in best_text for k in KEYWORDS):
                    reason = "too short" if len(best_text) < MIN_CHARS else "missing keywords"
                    skipped_pages.append({"file": fname, "page": i + 1, "reason": reason})
                    append_debug(f"Page {i + 1}: Skipped ({reason})", "warning")
                    root.after(0, lambda r=reason, p=i: update_ui_callback(f"  ⚠️ Page {p + 1}: Skipped ({r})"))
                    processed_count += 1
                    root.after(0, lambda pc=processed_count: progress_var.set(int((pc / total_pages) * 100)))
                    continue

                lines = [line for line in best_text.split("\n") if line.strip()]
                chunks = ["\n".join(lines[start:start + 20]) for start in range(0, len(lines), 20)]
                all_transactions = []

                for chunk_index, chunk_text in enumerate(chunks, start=1):
                    if cancelled: break
                    pause_event.wait()

                    prompt = f"""
You are a financial data extraction specialist.
Your task is to extract only the transaction data from the bank statement text provided below.

1.  **Input Analysis:** Focus solely on the content within the tables explicitly labeled "MOVIMENTOS DE CONTA". Ignore and do not extract any other text, including summary rows like "SALDO ANTERIOR", "SALDO CONTABILÍSTICO", or "TOTAL".
2.  **Required Fields:** For each transaction row you identify, extract the following information and map it to the specified keys:
    * "Data" -> "Date"
    * "Descritivo" -> "Description"
    * "Débito" -> "Debit"
    * "Crédito" -> "Credit"
    * "Saldo (Euros)" -> "Balance"
3.  **Output Format:** Your response must be a single, complete, and valid JSON object. Do not add any conversational text, explanations, or markdown fences (```json) before or after the JSON. The JSON object must follow this precise structure:
    * A top-level key named **"transactions"**.
    * The value of this key must be an array of transaction objects.
    * Each object in the array must contain the five keys listed above ("Date", "Description", "Debit", "Credit", "Balance").

    Example of the expected output format:
    {{"transactions":[{{"Date":"31.12.24","Description":"SALDO ANTERIOR","Debit":"100,00","Credit":"","Balance":"100,00"}}]}}

4.  **Handling Missing Data:** If a transaction does not have a value for 'Débito' or 'Crédito', leave the corresponding key's value as an empty string.
5.  **Exclusions:** Only extract valid transactions. Do not include summary rows or any other non-transactional text in the final JSON array.


                    Text:
                    {chunk_text}
                    """
                    try:
                        if test_mode:
                            output_text = '{"transactions":[{"Date":"01.01.25","Description":"Test Tx","Debit":"0,00","Credit":"100,00","Balance":"100,00"}]}'
                        elif mode == "local":
                            inputs = processor(text=prompt, return_tensors="pt")
                            outputs = model.generate(**inputs, max_new_tokens=MAX_TOKENS)
                            output_text = processor.decode(outputs[0], skip_special_tokens=True)
                        else:
                            response = client.chat.completions.create(
                                model=OPENAI_MODEL,
                                messages=[{"role": "user", "content": prompt}],
                                max_completion_tokens=MAX_TOKENS
                            )
                            output_text = response.choices[0].message.content
                            append_debug(f"OpenAI response page {i + 1} chunk {chunk_index}:\n{output_text}", "info")

                        all_transactions.extend(parse_json_safely(output_text))
                    except Exception as e:
                        append_debug(f"Chunk extraction failed page {i + 1} chunk {chunk_index}: {e}", "error")

                if all_transactions:
                    for t in all_transactions:
                        t["File"] = fname
                        t["Page/Sheet"] = i + 1
                    df_page = pd.DataFrame(all_transactions)
                    with pd.ExcelWriter(output_file, mode="a", if_sheet_exists="overlay") as writer:
                        df_page.to_excel(writer, index=False, header=False)
                    root.after(0, lambda n=len(all_transactions), p=i: update_ui_callback(
                        f"  ✅ Page {p + 1}: Extracted {n} transactions"))
                else:
                    root.after(0, lambda p=i: update_ui_callback(f"  ⚠️ Page {p + 1}: No transactions extracted"))
                    append_debug(f"No transactions extracted for page {i + 1}", "warning")

                processed_count += 1
                root.after(0, lambda pc=processed_count: progress_var.set(int((pc / total_pages) * 100)))
                gc.collect()

        elif ext in [".xlsx", ".xls"]:
            try:
                df = pd.read_excel(filepath)
                required_cols = ["Date", "Description", "Debit", "Credit", "Balance"]
                if not all(col in df.columns for col in required_cols):
                    append_debug(f"Excel {fname} missing required columns", "warning")
                    root.after(0, lambda f=fname: update_ui_callback(f"⚠️ Excel {f}: missing required columns"))
                else:
                    df["File"] = fname
                    df["Page/Sheet"] = "Sheet1"
                    with pd.ExcelWriter(output_file, mode="a", if_sheet_exists="overlay") as writer:
                        df.to_excel(writer, index=False, header=False)
                    root.after(0, lambda f=fname, n=len(df): update_ui_callback(f"✅ Excel {f}: Appended {n} rows"))
            except Exception as e:
                append_debug(f"Failed to process Excel {fname}: {e}", "error")

            processed_count += 1
            root.after(0, lambda pc=processed_count: progress_var.set(int((pc / total_pages) * 100)))

    if not cancelled:
        root.after(0, lambda: progress_var.set(100))
        root.after(0, lambda: update_ui_callback(f"\n✅ All files processed. Excel saved at {output_file}",
                                                 status="Completed"))
        winsound.MessageBeep(winsound.MB_ICONASTERISK)
        append_debug("All files processed successfully.", "info")


# ----------- GUI INTERFACE ----------- #
def cancel_process(root):
    global cancelled
    cancelled = True
    append_debug("Processing cancelled by user.", "warning")
    try:
        root.destroy()
    except:
        pass


def start_processing_ui():
    global excel_choice_var, selected_input_files, selected_excel_file

    selector.destroy()
    root = tk.Tk()
    root.title("Document Extraction Progress")
    root.geometry("600x800+400+100")

    text_box = tk.Text(root, height=35, width=70)
    text_box.pack(pady=10)

    progress_var = tk.IntVar()
    progress = ttk.Progressbar(root, variable=progress_var, maximum=100, length=500)
    progress.pack(pady=5)

    btn_frame_top = tk.Frame(root)
    btn_frame_top.pack(pady=5)

    status_label = tk.Label(btn_frame_top, text="Running", fg="green", font=("Arial", 10, "bold"))
    status_label.pack(side="left", padx=5)

    def toggle_pause():
        if pause_event.is_set():
            pause_event.clear()
            pause_btn.config(text="Resume")
            status_label.config(text="Paused", fg="orange")
        else:
            pause_event.set()
            pause_btn.config(text="Pause")
            status_label.config(text="Running", fg="green")

    pause_btn = tk.Button(btn_frame_top, text="Pause", width=20, command=toggle_pause)
    pause_btn.pack(side="left", padx=5)
    debug_btn = tk.Button(btn_frame_top, text="Show Debug Window", width=20, command=lambda: open_debug_window(root))
    debug_btn.pack(side="left", padx=5)

    cancel_btn = tk.Button(root, text="Cancel", width=20, command=lambda: cancel_process(root))
    cancel_btn.pack(side="bottom", pady=10)

    def append_text(msg, status=None):
        text_box.insert(tk.END, msg + "\n")
        text_box.see(tk.END)
        if status:
            status_label.config(text=status, fg="green")

    def on_close():
        cancel_process(root)

    root.protocol("WM_DELETE_WINDOW", on_close)

    total_pages = 0
    for filepath in selected_input_files:
        ext = os.path.splitext(filepath)[1].lower()
        if ext == ".pdf":
            try:
                pages = convert_from_path(filepath)
                total_pages += len(pages)
            except:
                total_pages += 1
        else:
            total_pages += 1

    data_to_pass = {
        'update_ui_callback': append_text,
        'progress_var': progress_var,
        'root': root,
        'total_pages': total_pages,
        'excel_choice_var': excel_choice_var,
        'selected_excel_file': selected_excel_file
    }

    threading.Thread(
        target=process_files,
        args=(data_to_pass,),
        daemon=True
    ).start()

    root.mainloop()


# ----------- MAIN SETUP WINDOW ----------- #
def toggle_test_mode():
    global test_mode
    test_mode = not test_mode
    status = "ON" if test_mode else "OFF"
    test_mode_label.config(text=f"Test Mode: {status}")


def choose_input_files():
    global selected_input_files
    files = filedialog.askopenfilenames(title="Select PDF/Excel files",
                                        filetypes=[("PDF/Excel files", "*.pdf *.xlsx *.xls")])
    if files:
        selected_input_files = list(files)
        file_label.config(text=f"{len(files)} file(s) selected")


def choose_excel_file():
    global selected_excel_file
    file_path = filedialog.askopenfilename(title="Select Excel file to append",
                                           filetypes=[("Excel files", "*.xlsx *.xls")])
    if file_path:
        selected_excel_file = file_path
        excel_file_label.config(text=f"Selected: {os.path.basename(file_path)}")


def update_excel_button():
    global selected_excel_file
    if excel_choice_var.get() == "append":
        btn_select_excel.config(state="normal")
        if selected_excel_file:
            excel_file_label.config(text=f"Selected: {os.path.basename(selected_excel_file)}")
    else:
        btn_select_excel.config(state="disabled")
        excel_file_label.config(text="No file selected")
        selected_excel_file = ""


def store_mode(selected_mode):
    global mode
    mode = selected_mode
    for btn in [local_btn, openai_btn]:
        btn.config(relief="raised")
    if selected_mode == "local":
        local_btn.config(relief="sunken")
    else:
        openai_btn.config(relief="sunken")


def run_processing():
    if not selected_input_files:
        messagebox.showwarning("No files", "Please select files to process first.")
        return
    if not mode:
        messagebox.showwarning("No model selected", "Please select a model first.")
        return

    # Check if a file is selected for 'append' mode before starting
    if excel_choice_var.get() == "append" and not selected_excel_file:
        messagebox.showwarning("No Excel File", "Please select an existing Excel file to append to.")
        return

    # The fix to handle the 'new' excel creation is already in place.
    start_processing_ui()


# ----------- MAIN WINDOW SETUP ----------- #
selector = tk.Tk()
selector.title("Setup Options")
selector.resizable(False, False)

excel_choice_var = tk.StringVar(value="new")

test_frame = tk.LabelFrame(selector, text="Test Mode", padx=10, pady=10, fg="blue")
test_frame.pack(fill="x", padx=10, pady=5)
test_mode_label = tk.Label(test_frame, text="Test Mode: OFF", fg="blue")
test_mode_label.pack(anchor="w")
tk.Button(test_frame, text="Toggle Test Mode", command=toggle_test_mode).pack(anchor="w", pady=5)

file_frame = tk.LabelFrame(selector, text="Select Files to Process", padx=10, pady=10, fg="brown")
file_frame.pack(fill="x", padx=10, pady=5)
file_label = tk.Label(file_frame, text="No files selected", fg="blue")
file_label.pack(anchor="w", pady=(0, 5))
tk.Button(file_frame, text="Choose PDF/Excel Files", command=choose_input_files).pack(anchor="w", pady=2)

excel_frame = tk.LabelFrame(selector, text="Excel Options", padx=10, pady=10, fg="green")
excel_frame.pack(fill="x", padx=10, pady=5)
tk.Radiobutton(excel_frame, text="Create New Excel", variable=excel_choice_var, value="new",
               command=update_excel_button).pack(anchor="w")
tk.Radiobutton(excel_frame, text="Append to Existing Excel", variable=excel_choice_var, value="append",
               command=update_excel_button).pack(anchor="w")
excel_file_label = tk.Label(excel_frame, text="No file selected", fg="blue")
excel_file_label.pack(anchor="w", pady=(5, 0))
btn_select_excel = tk.Button(excel_frame, text="Choose Excel File", command=choose_excel_file, state="disabled")
btn_select_excel.pack(anchor="w", pady=2)

model_frame = tk.LabelFrame(selector, text="Model Options", padx=10, pady=10, fg="purple")
model_frame.pack(fill="x", padx=10, pady=5)
local_btn = tk.Button(model_frame, text="Local Qwen (CPU)", width=25, command=lambda: store_mode("local"))
local_btn.pack(pady=2)
openai_btn = tk.Button(model_frame, text="OpenAI GPT-4o-mini", width=25, command=lambda: store_mode("openai"))
openai_btn.pack(pady=2)

run_btn = tk.Button(selector, text="Run Processing", width=25, command=run_processing)
run_btn.pack(pady=10)

selector.update_idletasks()
total_height = sum(w.winfo_reqheight() + 10 for w in selector.winfo_children())
selector.geometry(f"450x{total_height + 20}+600+200")

selector.mainloop()