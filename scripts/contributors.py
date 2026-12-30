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
another ID for that login now, its entry doesn't count.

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
ID = re.compile(r"# ID of (\S+): (\d+)\s*")
_cache = []  # the list, once it has been read
_github = {}  # what GitHub has said about an account

policy = configparser.ConfigParser()
with open(os.path.join(HERE, "policy.ini"), encoding="utf-8") as f:
    policy.read_file(f)


def gh(*args, stdin=None):
    r = subprocess.run(["gh", *args], capture_output=True, text=True, input=stdin)
    if r.returncode:
        raise RuntimeError(f"gh {' '.join(args[:4])}: {r.stderr.strip()}")
    return r.stdout


def rate_limited(error):
    return "api rate limit exceeded" in str(error).lower()


def ask(*args):
    """`gh api`, with two more attempts. Then an error: nobody should lose or gain trust
    because of a network problem."""
    for wait in (2, 8, None):
        try:
            return gh("api", *args)
        except RuntimeError:
            if wait is None:
                raise
            time.sleep(wait)


def parse(text):
    return [l.strip() for l in text.splitlines() if l.strip() and not l.startswith("#")]


def recorded(text):
    """{login: account ID} for the logins on the list that have one, in lower case."""
    ids = {m[1].lower(): int(m[2]) for m in map(ID.fullmatch, text.splitlines()) if m}
    return {l.lower(): ids[l.lower()] for l in parse(text) if l.lower() in ids}


def with_added(text, accounts):
    """The file with these accounts ({login: ID}) added: its comments, the IDs, the sorted logins.
    An ID that is there already stays."""
    ids = {**{l.lower(): i for l, i in accounts.items() if i}, **recorded(text)}
    known = {l.lower() for l in parse(text)}
    names = sorted(parse(text) + [l for l in accounts if l.lower() not in known], key=str.lower)
    comments = [l for l in text.splitlines() if l.startswith("#") and not ID.fullmatch(l)]
    return "\n".join(comments + [f"# ID of {l}: {ids[l.lower()]}" for l in names if l.lower() in ids] + names) + "\n"


def read():
    return ask(f"repos/{REPO}/contents/{FILE}?ref={BRANCH}", "-H", "Accept: application/vnd.github.raw")


def trusted_logins():
    """The logins on the list, in lower case, each with its account ID there or None."""
    if not _cache:
        text = read()
        _cache.append({**dict.fromkeys(l.lower() for l in parse(text)), **recorded(text)})
    return _cache[0]


def account_id(login):
    """The ID of the account that has this login now, or None if there is none."""
    try:
        return int(ask(f"users/{login}", "--jq", ".id"))
    except RuntimeError as e:
        if "HTTP 404" not in str(e):
            raise


def other_account(login):
    """Why this login's entry in the list doesn't count, or None: another account has the login now."""
    key = login.lower()
    listed = trusted_logins().get(key)
    if listed is None:
        return None
    if ("other", key) not in _github:
        now, why = account_id(key), None
        if now != listed:
            why = (f"{login} is on the trusted-contributor list with the account ID {listed}, but GitHub now reports "
                   f"{now or 'no account'} for this login. The entry doesn't count until a maintainer has checked it.")
            print(why, file=sys.stderr)
        _github["other", key] = why
    return _github["other", key]


def can_write(login):
    """Write access to the repository. GitHub tells only those who have it themselves."""
    if ("write", login) not in _github:
        try:
            permission = gh("api", f"repos/{REPO}/collaborators/{login}/permission", "--jq", ".permission")
        except RuntimeError as e:
            if rate_limited(e):  # never treat an exhausted token as a negative answer
                raise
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
    Without one ("" if there is none to go by), this asks whether the account can write, and a bot
    counts only if it is listed."""
    key = login.lower()
    if key in maintainers():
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
    for u in users:
        if recorded(before).get(u["login"].lower(), u["id"]) != u["id"]:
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
    ids = {l: account_id(l) for l in parse(text)}
    for login, now in ids.items():
        if not now or now != recorded(text).get(login.lower(), now):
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
