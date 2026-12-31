#!/usr/bin/env python3
"""Reject constructs that proofs never need: axioms, unsafe code, kernel bypasses, and code that runs when
a file is compiled (it would run on every contributor's and reviewer's machine). This only reads text, so
CI runs it before it compiles anything.

    scripts/check-sources.sh [FILE_OR_DIR...]   # without arguments the whole project, also its file modes

scripts/review-gate.py takes `WORDS` and `COMMANDS` from here and adds others that only need a review.
"""
import os
import re
import subprocess
import sys

BYPASS = "forbidden construct (axiom, unsafe code, native_decide or kernel bypass)"
RUNS = "code that runs at compile time (#eval, run_cmd, IO, initialize, custom syntax, macros or elaborators)"
STARTS = "a program or the network at compile time (#leansearch, #loogle, bv_decide, trace.profiler.serve)"
MODE = "not an ordinary file: it is executable or a link"

# What is rejected wherever it stands, also in comments: {a text that all its matches contain: pattern}.
# The text saves time: hardly any file contains one of them, and the others need no search.
KERNEL = {"implemented_by": r"implemented_by", "native_decide": r"native_decide", "skipKernelTC": r"skipKernelTC",
          "addDecl": r"addDecl\w*", "unsafe": r"unsafe[A-Z]\w*",
          "educeBool": r"(?:of)?[rR]educeBool", "educeNat": r"(?:of)?[rR]educeNat"}
CODE = {"run_": r"run_(?:cmd|conv|elab|meta|tacq?|io)", "by_elab": r"by_elabq?", "_rules": r"(?:macro|elab)_rules",
        "initialize": r"(?:builtin_)?initialize(?:_decl)?", "include_": r"include_(?:str|bytes)", "IO": r"BaseIO|EIO",
        "simproc": r"(?:builtin_)?(?:d|cbv_)?simproc(?:_decl|_pattern)?", "grind_prop": r"(?:builtin_)?grind_propagator",
        "declare_": r"declare_(?:\w+_)?(?:syntax_cat|config_elab|like_tactic)\w*", "set_lib": r"set_library_suggestions"}
# Tactics, terms and an option of the libraries that start a program or use the network.
PROGRAMS = {"bv_": r"bv_(?:decide|check)", "idbg": r"idbg", "profiler": r"profiler»?\.«?serve"}
WORDS = "|".join([*KERNEL.values(), *CODE.values(), *PROGRAMS.values()])
SEARCHES = r"#(?:leansearch|statesearch|loogle|search|clear_deprecations)"  # they are commands, terms and tactics
COMMANDS = rf"#(?:eval|exit|guard|reduce|synth|html|widget|sample|test)|eval%|{SEARCHES}"
# Lean ends a number where a letter comes that can't belong to it, and begins a new word, as in `1macro`.
BEGIN = r"(?:\b|(?<!\w)\d\w*?)"

# Attributes that hand a definition to Lean as code. The first ones count anywhere in a list, the others
# where the name of an attribute stands, as in `simp, norm_num _ + _` or `reassoc (attr := norm_num _)`.
ANYWHERE = r"(?:builtin_)?init|extern|command_elab|term_elab|tactic|macro|app_unexpander|delab"
NAMES = (rf"(?:builtin_)?(?:{ANYWHERE}|\w+_elab|app_delab|(?:\w+_)?(?:parser|parenthesizer|formatter)|run_\w+_hooks|"
         r"\w*simproc\w*|sevalproc|cpass|frameproc|sym_discharger|doElem_control_info|grind_tactic|try_tactic|"
         r"try_suggestion|norm_num|positivity|gcongr_forward|env_linter|tacticAnalysis|quot_precheck|\w+_code_action|"
         r"widget_module|server_rpc_method\w*|doc_\w+|deferred_doc_check|library_suggestions|missing_docs_handler|"
         r"package_code_quality_check|expr_presenter|prime_cert|program_certificate|inclusion_(?:ext|op|param)|"
         r"hypothesis_(?:ext|op)|bareiss_ext|polynomial_infer_base)")
IN_LIST = re.compile(rf"\b(?:{ANYWHERE})\b|(?:[\[,]|:=)\s*(?:(?:local|scoped)\s+)?{NAMES}\b(?!\.)", re.ASCII)

# `code` stops at these. None of them can stand inside of a `macro`, `elab` or `syntax` command.
KEYWORDS = ("abbrev|attribute|by|class|def|elab|end|example|fun|have|instance|lemma|let|macro|namespace|open|section|"
            "set_option|structure|syntax|theorem|unsafe|variable")
STOP = re.compile(rf"=>|-/|λ|{KEYWORDS}")


def _rule(message, key, pattern, code=None):
    return message, key, re.compile(pattern, re.ASCII | re.M), code and re.compile(code)


def _at_line_start(modifiers, word):
    return rf"^[^\S\n]*(?:(?:{modifiers}|@\[[^\]\n]*\])[^\S\n]*)*{word}\b"


# (message, a text that all matches contain, pattern, what the code after it has to look like)
RULES = [
    *(_rule(BYPASS, k, rf"{BEGIN}(?:{p})\b") for k, p in KERNEL.items()),
    *(_rule(BYPASS, k, k) for k in ("implemented_by", "native_decide", "skipKernelTC", "addDeclWithoutChecking")),
    *(_rule(RUNS, k, rf"{BEGIN}(?:{p})\b") for k, p in CODE.items()),
    *(_rule(STARTS, k, rf"{BEGIN}(?:{p})\b") for k, p in PROGRAMS.items()),
    _rule(STARTS, "#", SEARCHES),
    *(_rule(RUNS, k, COMMANDS) for k in ("#", "eval%")),
    _rule(RUNS, "IO", rf"{BEGIN}IO»?\."),
    _rule(RUNS, "IO", rf"{BEGIN}(?:open|namespace|export)\b", r"\s+(?:[^\s()]+\s+)*(?:_root_\.)?IO\b"),
    *(_rule(BYPASS, k, _at_line_start("public|private|protected|noncomputable", k)) for k in ("axiom", "unsafe")),
    _rule(BYPASS, "unsafe", rf"{BEGIN}unsafe\b", r"\s*(?:(?:private|protected|noncomputable|partial)\s+)*(?:abbrev|def|"
                                                 r"theorem|lemma|instance|example|opaque|axiom|inductive|structure|class)\b"),
    # At the beginning of a line, or inside of it if a whole command follows. Otherwise the word is prose.
    *(_rule(RUNS, k, _at_line_start("public|local|scoped|private|meta", k)) for k in ("macro", "elab", "syntax")),
    *(_rule(RUNS, k, rf"{BEGIN}{k}\b", r".*:\s*[\w.]+\s*(?:<=\s*[\w.]+\s*)?=>") for k in ("macro", "elab")),
    _rule(RUNS, "syntax", rf"{BEGIN}syntax\b", r'\s*[\w.]+\s*:=|.*"".*:\s*(?:term|command|tactic|conv|doElem|attr|'
                                               r"level|stx|prec|prio)"),
    _rule(RUNS, "add_aesop_rules", r"add_aesop_rules\b", r".*\btactic\b"),
    # Lists of attributes on one line, with what their comments and strings say. `findings` reads whole lists.
    _rule(BYPASS, "extern", r"(?:@|attribute *)\[[^\]\n]*\bextern\b"),
    _rule(RUNS, "@[", rf"@\[[^\]\n]*\b(?:{ANYWHERE})\b"),
    _rule(RUNS, "attribute", rf"attribute *\[[^\]\n]*\b(?:{ANYWHERE})\b"),
    # Options that name code or a program to start.
    _rule(BYPASS, "debug", r"set_option\b", r"\s*debug\s*\."),
    _rule(RUNS, "solver", r"set_option\b", r"\s*sat\s*\.\s*solver\b"),
    _rule(BYPASS, "native", r"\+«?native\b"),
    _rule(BYPASS, "native", r"native»?\s*:=\s*true\b"),
]
_functions = _rule(RUNS, "", "", r"\b(?:discharge|proc|suspend|discharger|preprocessors)\s*:=|"
                                 r"\boracle\s*:=(?!\s*[\w.]*\b(?:fourierMotzkin|simplexAlgorithm(?:Sparse|Dense))\b)|"
                                 r"\bconfig\s*:=(?!\s*\{)|\bconfig\s*:=\s*\{.*(?:\bwith\b|\.\.)")[3]
# Tactics whose options can hold code: (message, a text that all matches contain, tactic, what the options contain)
TACTICS = [
    _rule(BYPASS, "native", r"decide\b", r"\bnative\s*:="),
    _rule(BYPASS, "config", r"decide\b", r"\bconfig\s*:=(?!\s*\{)"),
    _rule(RUNS, "tactic", r"aesop\w*", r"\badd\b.*\btactic\b"),
    *((RUNS, k, re.compile(rf"{k}\b", re.ASCII), _functions) for k in (
        "linarith", "solve_by_elim", "apply_rules", "apply_assumption")),
]
KEYS = {rule[1] for rule in RULES + TACTICS}
LISTS = [re.compile(r"@(?=\[)"), re.compile(r"attribute\b", re.ASCII)]

PIECE = re.compile(r"""(?P<blank>\s+|--[^\n]*)|(?P<comment>/-)|(?P<name>«[^»\n]*»)|"""
                   r"""(?P<text>r(?P<n>\#*)".*?"(?P=n)|"(?:[^"\\]|\\.)*"|'(?:\\[^\n][^'\n]*|[^\\'\n])')|"""
                   r"""[^\W\d][\w'!?]*|\w+|=>|-/|.""", re.S)


def pieces(text, i):
    """The pieces of the Lean code from `i` on. A comment is a blank, a string or character is `""`, and an
    ordinary name in «» is without them."""
    while m := PIECE.match(text, i):
        piece, kind, i = m[0], m.lastgroup, m.end()
        if kind == "comment":
            depth = 1
            while depth and (m := re.compile(r"/-|-/").search(text, i)):
                depth, i = depth + (1 if m[0] == "/-" else -1), m.end()
            if depth:
                return
        elif kind == "name":
            piece = piece[1:-1] if re.fullmatch(rf"(?!(?:{KEYWORDS})$)\w+", piece[1:-1]) else "x"
        yield " " if kind in ("blank", "comment") else '""' if kind == "text" else piece


def code(text, i):
    """The code from `i` to the next `=>`, end of a comment or keyword."""
    out = []
    for piece in pieces(text, i):
        out.append(piece)
        if STOP.fullmatch(piece):
            break
    return "".join(out)


def options(text, i, one=False):
    """What follows the name of a tactic at `i`: everything in brackets, `+x`, `only` and the like. With `one`
    only the first pair of brackets."""
    out, depth = [], 0
    for piece in pieces(text, i):
        if piece in ("(", "[", "{"):
            depth += 1
        elif not depth and piece != " " and (one or not (piece in ("only", *"+-*!?") or out[-1:] in (["+"], ["-"]))):
            break
        out.append(piece)
        if piece in (")", "]", "}"):
            depth -= 1
            if one and not depth:
                break
    return "".join(out)


def findings(text):
    """{number of a line: message} for a Lean file."""
    found = {}
    keys = {k for k in KEYS if k in text}

    def add(m, message):
        found.setdefault(text.count("\n", 0, m.start()) + 1, message)

    for message, key, pattern, follows in RULES:
        for m in pattern.finditer(text) if key in keys else ():
            if not follows or follows.match(code(text, m.end())):
                add(m, message)
    for message, key, pattern, contain in TACTICS:
        for m in pattern.finditer(text) if key in keys else ():
            if contain.search(options(text, m.end())):
                add(m, message)
    for start in LISTS:
        for m in start.finditer(text):
            attributes = options(text, m.end(), one=True).lstrip()
            if attributes.startswith("[") and IN_LIST.search(attributes):
                add(m, RUNS)
    return found


def lean_files(paths):
    for path in paths:
        if os.path.isdir(path):
            for folder, folders, files in os.walk(path):
                folders.sort()
                yield from (os.path.join(folder, f) for f in sorted(files) if f.endswith(".lean"))
        elif path.endswith(".lean"):
            yield path


def modes(paths):
    """The files under these paths that git doesn't hold as ordinary ones."""
    r = subprocess.run(["git", "ls-files", "-sz", "--", *paths], capture_output=True)
    if r.returncode:
        print("file modes not checked:", r.stderr.decode(errors="replace").strip(), file=sys.stderr)
    return [f.split("\t", 1)[1] for f in os.fsdecode(r.stdout).split("\0") if f and not f.startswith("100644 ")]


def main(args):
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    sys.stdout.reconfigure(errors="backslashreplace")
    errors = []
    for path in lean_files(args or ["SectionConjecture", "SectionConjecture.lean"]):
        with open(path, "rb") as f:
            text = f.read().decode("utf-8", "surrogateescape")
        for number, message in sorted(findings(text).items()):
            print(f"{path}:{number}:{text.split(chr(10))[number - 1]}")
            errors.append(message)
    for path in [] if args else modes(["SectionConjecture", "SectionConjecture.lean", "blueprint"]):
        print(path)
        errors.append(MODE)
    for message in dict.fromkeys(errors):
        print(f"::error::{message}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
