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

COMMENTS = ". This counts in comments too: use other words there"
BYPASS = "forbidden construct (axiom, unsafe code, native_decide or kernel bypass)" + COMMENTS
RUNS = ("code that runs at compile time (#eval, run_cmd, IO, initialize, custom syntax, macros or elaborators, "
        "attributes such as norm_num, positivity, simproc or app_delab, functions in the options of tactics)" + COMMENTS)
STARTS = ("a program, the network or a file at compile time (#leansearch, #loogle, bv_decide, trace.profiler.serve, "
          "aesop.stats.file)" + COMMENTS)
UNREAD = "too many brackets or comments that lie inside of each other or don't end: the rest wasn't checked"
MODE = ("not an ordinary file: it is executable or a link. Repair: `git update-index --chmod=-x FILE`, then commit; "
        "replace a link by the file")
LIMIT = 300_000  # `findings` stops when it has read this many characters more than four times the file

# What is rejected wherever it stands, also in comments: {a text that all its matches contain: pattern}.
# The text saves time: hardly any file contains one of them, and the others need no search.
KERNEL = {"implemented_by": r"implemented_by", "native_decide": r"native_decide", "skipKernelTC": r"skipKernelTC",
          "addDecl": r"addDecl\w*", "unsafe": r"unsafe[A-Z]\w*",
          "educeBool": r"(?:of)?[rR]educeBool", "educeNat": r"(?:of)?[rR]educeNat"}
CODE = {"run_": r"run_(?:cmd|conv|elab|meta|tacq?|io)", "by_elab": r"by_elabq?", "_rules": r"(?:macro|elab)_rules",
        "initialize": r"(?:builtin_)?initialize(?:_decl)?", "include_": r"include_(?:str|bytes)", "IO": r"BaseIO|EIO",
        "simproc": r"(?:builtin_)?(?:d|cbv_)?simproc(?:_decl|_pattern)?", "grind_prop": r"(?:builtin_)?grind_propagator",
        "declare_": r"declare_(?:\w+_)?(?:syntax_cat|config_elab|like_tactic)\w*", "set_lib": r"set_library_suggestions"}
# Tactics, terms and options of the libraries that start a program, use the network or write a file.
PROGRAMS = {"bv_": r"bv_(?:decide|check)", "idbg": r"idbg", "profiler": r"profiler»?\.«?(?:serve|output)",
            "stats": r"stats»?\.«?file"}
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
IN_LIST = re.compile(rf"\b(?P<any>{ANYWHERE})\b|(?:[\[,]|:=)\s*(?:(?:local|scoped)\s+)?(?P<name>{NAMES})\b(?!\.)",
                     re.ASCII)

# `code` stops at these. None of them can stand inside of a `macro`, `elab` or `syntax` command.
KEYWORDS = ("abbrev|attribute|by|class|def|elab|end|example|fun|have|instance|lemma|let|local|macro|namespace|notation|"
            "open|section|set_option|structure|syntax|theorem|unsafe|variable")
STOP = re.compile(rf"=>|-/|λ|{KEYWORDS}")
GOES_ON = re.compile(r"\.(?:[^\W\d]|«)")  # after a word that is only a part of a name


def _rule(message, key, pattern, code=None):
    return message, key, re.compile(pattern, re.ASCII | re.M), code and re.compile(code, re.S)


def _at_line_start(modifiers, word):
    return rf"^[^\S\n]*(?:(?:{modifiers}|@\[[^\]\n]*\])[^\S\n]*)*(?P<word>{word})"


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
    *(_rule(BYPASS, k, _at_line_start("public|private|protected|noncomputable", rf"{k}(?=\s|«|/-|--)"))
      for k in ("axiom", "unsafe")),
    _rule(BYPASS, "unsafe", rf"{BEGIN}unsafe\b", r"\s*(?:(?:private|protected|noncomputable|partial)\s+)*(?:abbrev|def|"
                                                 r"theorem|lemma|instance|example|opaque|axiom|inductive|structure|class)\b"),
    # At the beginning of a line, or inside of it if a whole command follows. Otherwise the word is prose.
    *(_rule(RUNS, k, _at_line_start("public|local|scoped|private|meta", rf"{k}\b")) for k in ("macro", "elab", "syntax")),
    *(_rule(RUNS, k, rf"{BEGIN}{k}\b", r".*:\s*[\w.]+\s*(?:<=\s*[\w.]+\s*)?=>") for k in ("macro", "elab")),
    _rule(RUNS, "syntax", rf"{BEGIN}syntax\b", r'\s*[\w.]+\s*:=|.*"".*:\s*(?:term|command|tactic|conv|doElem|attr|'
                                               r"level|stx|prec|prio)"),
    _rule(RUNS, "add_aesop_rules", r"add_aesop_rules\b", r".*\btactic\b"),
    # Lists of attributes on one line, with what their comments and strings say. `findings` reads whole lists.
    # A list without `word` matches too: then the search goes on after it, not inside of it.
    _rule(BYPASS, "extern", r"(?:@|attribute *)\[(?:[^\]\n]*\b(?P<word>extern)\b|[^\]\n]*)"),
    _rule(RUNS, "@[", rf"@\[(?:[^\]\n]*\b(?P<word>{ANYWHERE})\b|[^\]\n]*)"),
    _rule(RUNS, "attribute", rf"attribute *\[(?:[^\]\n]*\b(?P<word>{ANYWHERE})\b|[^\]\n]*)"),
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
LISTS = [(RUNS, "@[", re.compile(r"@(?=\[)"), IN_LIST), (RUNS, "attribute", re.compile(r"attribute\b", re.ASCII), IN_LIST)]
KEYS = {rule[1] for rule in RULES + TACTICS + LISTS}

PIECE = re.compile(r"""(?P<blank>\s+|--[^\n]*)|(?P<comment>/-)|(?P<name>«[^»\n]*»)|"""
                   r"""(?P<text>r(?P<n>\#*)".*?"(?P=n)|"(?:[^"\\]|\\.)*"|'(?:\\[^\n][^'\n]*|[^\\'\n])')|"""
                   r"""[^\W\d][\w'!?]*|\w+|=>|-/|.""", re.S)


def pieces(text, i):
    """The pieces of the Lean code from `i` on, each with its end. A comment is a blank and a string or character is
    `""`, both with their line breaks. An ordinary name in «» is without them."""
    while m := PIECE.match(text, i):
        start, piece, kind, i = i, m[0], m.lastgroup, m.end()
        if kind == "comment":
            depth = 1
            while depth and (m := re.compile(r"/-|-/").search(text, i)):
                depth, i = depth + (1 if m[0] == "/-" else -1), m.end()
            if depth:
                i = len(text)
        elif kind == "name":
            piece = piece[1:-1] if re.fullmatch(rf"(?!(?:{KEYWORDS})$)\w+", piece[1:-1]) else "x"
        if kind in ("blank", "comment", "text"):
            lines = "\n" * text.count("\n", start, i)
            piece = '""' + lines if kind == "text" else lines or " "
        yield piece, i


def code(text, i):
    """The code from `i` to the next `=>`, end of a comment or keyword, and where it ends."""
    out = []
    for piece, i in pieces(text, i):
        out.append(piece)
        if piece in ("=>", "-/") or STOP.fullmatch(piece) and out[-2:-1] != ["."] and not GOES_ON.match(text, i):
            break
    return "".join(out), i


def options(text, i, one=False):
    """What follows the name of a tactic at `i`: everything in brackets, `+x`, `only` and the like, and where it
    ends. With `one` only a first pair of square brackets."""
    out, depth = [], 0
    for piece, i in pieces(text, i):
        if piece == "[" or piece in ("(", "{") and (depth or not one):
            depth += 1
        elif not depth and piece.strip() and (one or not (piece in ("only", *"+-*!?") or out[-1:] in (["+"], ["-"]))):
            break
        out.append(piece)
        if piece in (")", "]", "}"):
            depth -= 1
            if one and not depth:
                break
    return "".join(out), i


def findings(text):
    """{number of a line: (message, what was found there)} for a Lean file."""
    found, left = {}, LIMIT + 4 * len(text)
    keys = {k for k in KEYS if k in text}

    def add(message, i, what, before=""):  # `what` comes after `before`, the code from `i` on
        line = text.count("\n", 0, i) + before.count("\n") + 1
        found.setdefault(line, (message, " ".join(re.sub("[«»]", "", what).split())[:60]))

    for message, key, pattern, follows in RULES:
        for m in pattern.finditer(text) if key in keys else ():
            if pattern.groups and not m.lastgroup:
                continue
            after, end = code(text, m.end()) if follows else ("", m.end())
            word, f = m.lastgroup or 0, follows and follows.match(after)
            if f or not follows:
                add(message, m.start(word), m[word] + (f[0] if f else ""))
            left -= end - m.end()
            if left < 0:
                add(UNREAD, m.start(), m[0])
                return found
    for message, key, pattern, contain in TACTICS + LISTS:
        for m in pattern.finditer(text) if key in keys else ():
            after, end = options(text, m.end(), one=contain is IN_LIST)
            if f := contain.search(after):
                word = f.lastgroup or 0
                add(message, m.end(), f[word], after[:f.start(word)])
            left -= end - m.end()
            if left < 0:
                add(UNREAD, m.start(), m[0])
                return found
    return found


def lean_files(paths):
    def fail(error):
        raise error

    for path in paths:
        if os.path.isdir(path):
            for folder, folders, files in os.walk(path, onerror=fail):
                folders.sort()
                for file in sorted(os.path.join(folder, f) for f in files if f.endswith(".lean")):
                    if os.path.islink(file) and not os.path.exists(file):  # `modes` finds it if git has it
                        print("left out, a link to nothing:", file, file=sys.stderr)
                    else:
                        yield file
        elif path.endswith(".lean") or not os.path.exists(path):
            yield path


def modes(paths):
    """The files under these paths that git doesn't hold as ordinary ones."""
    r = subprocess.run(["git", "ls-files", "-sz", "--", *paths], capture_output=True)
    if r.returncode:
        reason = " ".join(r.stderr.decode(errors="replace").split())
        if os.path.exists(".git"):
            raise OSError(r.returncode, reason, "the file modes")
        print("file modes not checked:", reason, file=sys.stderr)
    return [f.split("\t", 1)[1] for f in os.fsdecode(r.stdout).split("\0") if f and not f.startswith("100644 ")]


def main(args):
    os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
    sys.stdout.reconfigure(errors="backslashreplace")
    errors = []
    try:
        for path in lean_files(args or ["SectionConjecture", "SectionConjecture.lean"]):
            with open(path, "rb") as f:
                text = f.read().decode("utf-8", "surrogateescape")
            for number, (message, what) in sorted(findings(text).items()):
                print(f"{path}:{number}: `{what}` in: {text.split(chr(10))[number - 1]}")
                errors.append(message)
        for path in [] if args else modes(["SectionConjecture", "SectionConjecture.lean", "blueprint"]):
            print(path)
            errors.append(MODE)
    except OSError as e:
        errors.append(f"can't read {e.filename}: {e.strerror}")
    for message in dict.fromkeys(errors):
        print(f"::error::{message}")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
