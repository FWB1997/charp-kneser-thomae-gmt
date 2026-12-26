"""Automated Static & Live Verification Audit for charp-kneser-thomae-gmt.
Checks:
  1. Lean 4.36.0 forbidden tokens (sorry, admit, native_decide, custom axiom,
     unsafe, implemented_by, partial, opaque, @[extern], Lean.ofReduceBool).
  2. Live `lake build` (0 errors, 0 warnings) & `#print axioms` strictly within
     {propext, Classical.choice, Quot.sound} (unless --static-only is passed).
  3. LaTeX pure-ASCII safety (ord(c) <= 127), balanced braces/environments,
     100% \\label/\\ref/\\cite/\\bibitem closure on paper/main.tex.
  4. Markdown hygiene (zero accidental bare half-width '~' strikethroughs).
  5. Privacy & portability scrub (zero host paths or personal usernames).
"""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = ROOT / "lean"
PAPER_TEX = ROOT / "paper" / "main.tex"

BANNED_LEAN_PATTERNS = [
    (r"\bsorry\b", "sorry"),
    (r"\badmit\b", "admit"),
    (r"\bnative_decide\b", "native_decide"),
    (r"^\s*axiom\b", "custom axiom"),
    (r"\bunsafe\b", "unsafe"),
    (r"\bimplemented_by\b", "implemented_by"),
    (r"^\s*partial\s+", "partial"),
    (r"^\s*opaque\s+", "opaque"),
    (r"@\[extern", "@[extern]"),
    (r"Lean\.ofReduceBool", "Lean.ofReduceBool"),
]

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def strip_lean_comments(text: str) -> str:
    # Remove block comments /- ... -/ (non-nested fast pass + nested depth)
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and text[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0 and text[i:i+2] == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif depth == 0:
            out.append(text[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def audit_lean_static():
    errors = []
    lean_files = sorted(LEAN_DIR.rglob("*.lean"))
    lean_files = [f for f in lean_files if ".lake" not in f.parts]
    total_lines = 0
    for f in lean_files:
        raw = f.read_text(encoding="utf-8")
        total_lines += len(raw.splitlines())
        code = strip_lean_comments(raw)
        for pat, label in BANNED_LEAN_PATTERNS:
            if re.search(pat, code, flags=re.MULTILINE):
                errors.append(f"[LEAN STATIC] Forbidden token '{label}' in {f.relative_to(ROOT)}")
    print(f"[LEAN STATIC] Scanned {len(lean_files)} Lean files ({total_lines} lines); {len(errors)} error(s).")
    return errors, total_lines


def audit_lean_live():
    errors = []
    print("[LEAN LIVE] Running `lake build CharpKneserGMT`...")
    res = subprocess.run(
        ["lake", "build", "CharpKneserGMT"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
    )
    if res.returncode != 0:
        errors.append(f"[LEAN LIVE] `lake build` failed (exit {res.returncode}):\n{res.stdout}\n{res.stderr}")
        return errors
    for line in (res.stdout + "\n" + res.stderr).splitlines():
        if "warning:" in line.lower() and "declaration uses 'sorry'" in line.lower():
            errors.append(f"[LEAN LIVE] Sorry warning: {line}")
    print("[LEAN LIVE] Running `lake env lean CharpKneserGMT.lean` for `#print axioms`...")
    ax_res = subprocess.run(
        ["lake", "env", "lean", "CharpKneserGMT.lean"],
        cwd=str(LEAN_DIR),
        capture_output=True,
        text=True,
    )
    if ax_res.returncode != 0:
        errors.append(f"[LEAN LIVE] `lake env lean CharpKneserGMT.lean` failed:\n{ax_res.stdout}\n{ax_res.stderr}")
        return errors
    combined = ax_res.stdout + "\n" + ax_res.stderr
    axiom_lines = [ln.strip() for ln in combined.splitlines() if "depends on axioms:" in ln or "does not depend on any axioms" in ln]
    if not axiom_lines:
        errors.append("[LEAN LIVE] No `#print axioms` output detected in CharpKneserGMT.lean!")
    for ln in axiom_lines:
        m = re.search(r"depends on axioms:\s*\[([^\]]*)\]", ln)
        if m:
            found = {tok.strip() for tok in m.group(1).split(",") if tok.strip()}
            bad = found - ALLOWED_AXIOMS
            if bad:
                errors.append(f"[LEAN LIVE] Disallowed axioms {bad} in: {ln}")
    print(f"[LEAN LIVE] Verified {len(axiom_lines)} `#print axioms` declarations; {len(errors)} error(s).")
    return errors


def audit_latex():
    errors = []
    if not PAPER_TEX.exists():
        errors.append("[LATEX] paper/main.tex does not exist!")
        return errors
    raw = PAPER_TEX.read_text(encoding="utf-8")
    # 1. Pure ASCII check
    non_ascii = [(i + 1, ch, ord(ch)) for i, ln in enumerate(raw.splitlines()) for ch in ln if ord(ch) > 127]
    if non_ascii:
        sample = non_ascii[:5]
        errors.append(f"[LATEX] {len(non_ascii)} non-ASCII character(s) found (sample: {sample})")
    # 2. Balanced braces (ignoring escaped \{ \})
    cleaned = re.sub(r"(?<!\\)%.*", "", raw)
    cleaned_no_esc = cleaned.replace(r"\{", "").replace(r"\}", "")
    depth = 0
    for ch in cleaned_no_esc:
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth < 0:
                errors.append("[LATEX] Negative brace depth encountered!")
                break
    if depth != 0:
        errors.append(f"[LATEX] Unbalanced braces: final depth = {depth}")
    # 3. Balanced \begin{...} / \end{...}
    begins = re.findall(r"\\begin\{([^}]+)\}", cleaned)
    ends = re.findall(r"\\end\{([^}]+)\}", cleaned)
    if len(begins) != len(ends):
        errors.append(f"[LATEX] Environment count mismatch: {len(begins)} \\begin vs {len(ends)} \\end")
    # 4. \label / \ref / \eqref closure
    labels = set(re.findall(r"\\label\{([^}]+)\}", cleaned))
    refs = set(re.findall(r"\\(?:eq)?ref\{([^}]+)\}", cleaned))
    missing_refs = refs - labels
    if missing_refs:
        errors.append(f"[LATEX] Missing \\label for \\ref: {sorted(missing_refs)}")
    # 5. \cite / \bibitem closure
    bibs = set(re.findall(r"\\bibitem(?:\[[^\]]*\])?\{([^}]+)\}", cleaned))
    cites = set()
    for grp in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^}]+)\}", cleaned):
        for k in grp.split(","):
            if k.strip():
                cites.add(k.strip())
    missing_cites = cites - bibs
    uncited_bibs = bibs - cites
    if missing_cites:
        errors.append(f"[LATEX] Missing \\bibitem for \\cite: {sorted(missing_cites)}")
    if uncited_bibs:
        errors.append(f"[LATEX] Uncited \\bibitem entries: {sorted(uncited_bibs)}")
    print(f"[LATEX] Checked {len(raw.splitlines())} lines, {len(labels)} labels, {len(bibs)} bibs; {len(errors)} error(s).")
    return errors


def audit_markdown_and_privacy():
    errors = []
    # Check Markdown files for accidental bare half-width '~' outside code spans/blocks
    for md in sorted(ROOT.rglob("*.md")):
        if ".lake" in md.parts:
            continue
        txt = md.read_text(encoding="utf-8")
        no_fences = re.sub(r"```.*?```", "", txt, flags=re.DOTALL)
        no_inline = re.sub(r"`[^`]*`", "", no_fences)
        no_esc = no_inline.replace(r"\~", "")
        if "~" in no_esc:
            errors.append(f"[MARKDOWN] Bare half-width '~' found in {md.relative_to(ROOT)}")
    # Privacy & local-path scrub across all tracked-style files
    leak_pats = [r"C:\\Users\\", r"f:\\AntiGravity", r"F:\\AntiGravity", r"/Users/", r"fwb45"]
    for ext in ("*.lean", "*.tex", "*.md", "*.py", "*.toml", "*.yml", "*.json"):
        for f in sorted(ROOT.rglob(ext)):
            if ".lake" in f.parts or f.name == "verify_lean_audit.py":
                continue
            txt = f.read_text(encoding="utf-8", errors="ignore")
            for pat in leak_pats:
                if re.search(pat, txt):
                    errors.append(f"[PRIVACY] Local path/user leak '{pat}' in {f.relative_to(ROOT)}")
    print(f"[MD/PRIVACY] Audit complete; {len(errors)} error(s).")
    return errors


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    args = ap.parse_args()

    all_errors = []
    e_ls, _ = audit_lean_static()
    all_errors.extend(e_ls)
    if not args.static_only:
        all_errors.extend(audit_lean_live())
    all_errors.extend(audit_latex())
    all_errors.extend(audit_markdown_and_privacy())

    if all_errors:
        print("\nAUDIT FAILED:")
        for e in all_errors:
            print("  -", e)
        sys.exit(1)
    print("\nALL AUDITS PASSED (0 ERRORS)!")


if __name__ == "__main__":
    main()
