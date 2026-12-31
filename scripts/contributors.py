#!/usr/bin/env python3
"""Who may do what: the one place where the scripts look up an account.

    scripts/contributors.py                 # list the trusted contributors
    scripts/contributors.py add LOGIN...    # for maintainers; takes effect at once
    scripts/contributors.py ids             # print the list with all account IDs; changes nothing

The list is the file trusted-contributors.txt on the branch `contributors`, which
only maintainers can change. It isn't on main, so that a new contributor doesn't
have to wait for CI and the merge queue. The scripts read it live.

Somebody else can register a login after its owner has given it up. The ID of an account
never changes. So the list can record it, in a line `# ID of LOGIN: NUMBER`. If GitHub reports
another ID for that login now, its entry doesn't count. Only well-formed logins count.

The numbers in the rules, such as the approvals that a pull request needs, are in policy.ini.
"""
import base64
import configparser
import json
import os
import re
import subprocess
import sys
import time

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
HERE = os.path.dirname(os.path.abspath(__file__))
BRANCH, FILE = "contributors", "trusted-contributors.txt"
URL = f"https://github.com/{REPO}/edit/{BRANCH}/{FILE}"
LOGIN = re.compile(r"[\w-]+(?:\[bot\])?", re.ASCII)
ID = re.compile(rf"# ID of ({LOGIN.pattern}): (\d+)\s*", re.ASCII)
_cache = []  # the list, once it has been read
_github = {}  # what GitHub has said about an account
_failed = set()  # requests that have failed for good; asked once more, but without waiting

policy = configparser.ConfigParser()
with open(os.path.join(HERE, "policy.ini"), encoding="utf-8") as f:
    policy.read_file(f)


class Unanswered(RuntimeError):
    """GitHub doesn't say who has a login now, or what this account may do. That concerns only this login."""


def gh(*args, stdin=None):
    r = subprocess.run(["gh", *args], capture_output=True, text=True, input=stdin)
    if r.returncode:
        raise RuntimeError(f"gh {' '.join(args[:4])}: {r.stderr.strip()}")
    return r.stdout


def rate_limited(error):
    return "api rate limit exceeded" in str(error).lower()


def refused(error):
    """Did GitHub answer that this isn't there, or not for us to see? Some of its limits on the number of
    requests come as HTTP 403 too, and they say nothing about what was asked."""
    limit = re.search(r"rate limit|abuse detection", str(error), re.I)
    return not limit and bool(re.search(r"HTTP 40[34]\b", str(error)))


def ask(*args, refusal=False):
    """`gh api`, with two more attempts. Then an error: nobody should lose or gain trust
    because of a network problem. With `refusal`, being `refused` is an answer, so it comes at once."""
    for wait in (None,) if args in _failed else (2, 8, None):
        try:
            return gh("api", *args)
        except RuntimeError as e:
            if refusal and (refused(e) or rate_limited(e)):
                raise
            if wait is None:
                _failed.add(args)
                raise
            time.sleep(wait)


def marked(pattern, text):
    """The JSON texts in the markers `<!-- name {...} -->` of a comment. `pattern` runs only up to the last
    end of a marker: anybody can write a comment, and without an end each beginning would cost a search."""
    ends = [m.end() for m in re.finditer(r"\}\s*-->", text)]
    return [m[1] for m in pattern.finditer(text, 0, max(ends, default=0))]


def parse(text):
    """The logins on the list. Only well-formed ones count."""
    return [l.strip() for l in text.split("\n") if LOGIN.fullmatch(l.strip())]


def recorded(text):
    """{login: its account IDs on the list}, in lower case. More than one is a mistake."""
    ids = {l.lower(): set() for l in parse(text)}
    for m in filter(None, map(ID.fullmatch, text.split("\n"))):
        ids.get(m[1].lower(), set()).add(int(m[2]))
    return ids


def others(text):
    """The lines that are neither a login nor an ID: comments, and perhaps mistakes."""
    return [l for l in text.split("\n") if l.strip() and not LOGIN.fullmatch(l.strip()) and not ID.fullmatch(l)]


def report_mistakes(text):
    for l in others(text):
        if not l.startswith("#") or re.match(r"#\W*ID\W+of\W", l, re.I):
            print(f"This line of the list doesn't count, please check it: {ascii(l)}", file=sys.stderr)


def with_added(text, accounts):
    """The file with these accounts ({login: ID}) added: its comments, the IDs, the sorted logins.
    What is there already stays."""
    ids = recorded(text)
    names = sorted(parse(text) + [l for l in accounts if l.lower() not in ids], key=str.lower)
    for login, number in accounts.items():
        if number and not ids.get(login.lower()):
            ids[login.lower()] = {number}
    lines = [f"# ID of {l}: {i}" for l in names for i in sorted(ids.get(l.lower(), ()))]
    return "\n".join(others(text) + lines + names) + "\n"


def read():
    return ask(f"repos/{REPO}/contents/{FILE}?ref={BRANCH}", "-H", "Accept: application/vnd.github.raw")


def trusted_logins():
    """The logins on the list, in lower case, each with its account IDs there."""
    if not _cache:
        _cache.append(recorded(read()))
    return _cache[0]


def account_id(login):
    """The ID of the account that has this login now, or None if there is none."""
    try:
        return int(ask(f"users/{login}", "--jq", ".id"))
    except (RuntimeError, ValueError) as e:
        if "HTTP 404" not in str(e):
            raise Unanswered(f"can't check the account of {login} now ({e})") from e


def other_account(login):
    """Why this login's entry in the list doesn't count, or None. Usually another account has the login now."""
    key = login.lower()
    listed = trusted_logins().get(key)
    if not listed:
        return None
    if ("other", key) not in _github:
        why = "with several account IDs" if len(listed) > 1 else None
        if not why and (now := account_id(key)) not in listed:
            why = f"with the account ID {min(listed)}, but GitHub now reports {now or 'no account'} for this login"
        if why:
            why = (f"{login} is on the trusted-contributor list {why}. "
                   "The entry doesn't count until a maintainer has checked it.")
            print(why, file=sys.stderr)
        _github["other", key] = why
    return _github["other", key]


def can_write(login):
    """Write access to the repository. GitHub tells only those who have it themselves."""
    if ("write", login) not in _github:
        try:
            permission = ask(f"repos/{REPO}/collaborators/{login}/permission", "--jq", ".permission", refusal=True)
        except RuntimeError as e:
            if rate_limited(e):  # never treat an exhausted token as a negative answer
                raise
            if not refused(e):
                raise Unanswered(f"can't check the access of {login} now ({e})") from e
            permission = ""
        _github["write", login] = permission.strip() in ("admin", "maintain", "write")
    return _github["write", login]


def code_owners():
    """[(pattern, {logins})] from CODEOWNERS (only `/file` and `/dir/` patterns)."""
    out = []
    with open(os.path.join(HERE, "..", ".github", "CODEOWNERS")) as f:
        for line in f:
            parts = line.split("#")[0].split()
            if parts:
                out.append((parts[0], {o.lstrip("@").lower() for o in parts[1:]}))
    return out


def maintainers():
    return set().union(*(owners for _, owners in code_owners()))


def role(login, association=None):
    """What an account may do: `maintainer`, `trusted` or `other`.

    Maintainers are the code owners. Trusted are the accounts on the list and those with access to
    the repository. For the author of a comment, GitHub says that in its `author_association`.
    Without one ("" if there is none to go by), this asks whether the account can write. Then a code
    owner has to have write access too, and a bot counts only if it is listed."""
    key = login.lower()
    if key in maintainers() and (association is not None or can_write(key)):
        return "maintainer"
    if association in ("OWNER", "MEMBER", "COLLABORATOR"):
        return "trusted"
    if key in trusted_logins() and not other_account(login):
        return "trusted"
    if association is None and not key.endswith("[bot]") and can_write(key):
        return "trusted"
    return "other"


def trusted(login, association=None):
    return role(login, association) != "other"


def add(logins):
    # The spelling of the GitHub account; an error if there is none.
    users = [json.loads(gh("api", f"users/{l.lstrip('@')}")) for l in logins]
    for u in users:
        print(f"{u['login']}: {u['name'] or 'no name given'}, {u['html_url']}")
    path = f"repos/{REPO}/contents/{FILE}"
    old = json.loads(gh("api", f"{path}?ref={BRANCH}"))
    before = base64.b64decode(old["content"]).decode()
    report_mistakes(before)
    for u in users:
        if recorded(before).get(u["login"].lower(), set()) - {u["id"]}:
            sys.exit(f"{u['login']} is on the list with another account ID. If the new account is the right one, "
                     f"remove the old lines first: {URL}")
    after = with_added(before, {u["login"]: u["id"] for u in users})
    if (parse(before), recorded(before)) == (parse(after), recorded(after)):
        print("already on the list")
        return
    gh("api", "-X", "PUT", path, "--input", "-", stdin=json.dumps({
        "message": "Trust " + ", ".join(u["login"] for u in users), "branch": BRANCH, "sha": old["sha"],
        "content": base64.b64encode(after.encode()).decode()}))
    # Pull requests they have opened already may be ready to merge now.
    for workflow in ("review-gate.yml", "maintenance.yml"):
        gh("workflow", "run", workflow, "--repo", REPO, "--ref", "main")
    print("added")


def with_ids():
    """The file with the ID of every account. One that is there already stays, even if GitHub reports another."""
    text = read()
    report_mistakes(text)
    ids = {l: account_id(l) for l in parse(text)}
    for login, now in ids.items():
        if not now or recorded(text)[login.lower()] - {now}:
            print(f"Please check {login}: GitHub reports {now or 'no account'}", file=sys.stderr)
    return with_added(text, ids)


if __name__ == "__main__":
    if sys.argv[1:2] == ["add"] and sys.argv[2:]:
        add(sys.argv[2:])
    elif sys.argv[1:] == ["ids"]:
        print(with_ids(), end="")
    elif not sys.argv[1:]:
        print("\n".join(sorted(trusted_logins())))
    else:
        sys.exit(__doc__)
