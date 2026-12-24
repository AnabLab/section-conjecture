#!/usr/bin/env python3
"""List what is waiting for you: your pull requests that need action, and your
claims that no open pull request of yours mentions. Read-only.

    python3 scripts/my-work.py

Prints nothing when nothing waits for you.
"""
import json
import os
import re
import subprocess

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
QUERY = """
query($q:String!){search(query:$q,type:ISSUE,first:50){nodes{... on PullRequest{
 number title url body isDraft mergeStateStatus mergeQueueEntry{position}
 commits(last:1){nodes{commit{statusCheckRollup{contexts(first:50){nodes{__typename
  ... on CheckRun{name conclusion completedAt} ... on StatusContext{context state description}}}}}}}
 timelineItems(last:1,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT]){
  nodes{... on RemovedFromMergeQueueEvent{createdAt reason}}}}}}}"""


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def actions(pr):
    """What the author has to do about a pull request."""
    out = []
    rollup = pr["commits"]["nodes"][0]["commit"]["statusCheckRollup"]
    passed = ""
    for c in (rollup or {"contexts": {"nodes": []}})["contexts"]["nodes"]:
        if c["__typename"] == "CheckRun" and c["name"] == "build" and c["conclusion"] in (
                "FAILURE", "TIMED_OUT", "STARTUP_FAILURE"):
            out.append("CI failed: read the log, fix it and push")
        if c["__typename"] == "CheckRun" and c["name"] == "build" and c["conclusion"] == "SUCCESS":
            passed = max(passed, c["completedAt"])
        if c["__typename"] == "StatusContext" and c["context"] == "review" and c["state"] == "FAILURE":
            out.append(f"{c['description']}: address every finding and push")
    if pr["mergeStateStatus"] == "DIRTY":
        out.append("conflicts with main: rebase and push")
    items = pr["timelineItems"]["nodes"]
    if not pr["mergeQueueEntry"] and items and passed and items[-1]["createdAt"] > passed:
        out.append(f"removed from the merge queue ({items[-1].get('reason') or 'no reason given'}): "
                   "rebase on main, fix the failure and push")
    if pr["isDraft"] and not out:
        out.append("still a draft: finish it, then run `gh pr ready`")
    return list(dict.fromkeys(out))


def main():
    prs = json.loads(gh("api", "graphql", "-f", f"query={QUERY}", "-f",
                        f"q=repo:{REPO} is:pr is:open author:@me"))["data"]["search"]["nodes"]
    for pr in sorted(prs, key=lambda p: p["number"]):
        for a in actions(pr):
            print(f"PR #{pr['number']}\t{pr['title']}\t{a}")
    text = "\n".join(f"{p['title']}\n{p['body']}" for p in prs)
    mentioned = {int(n) for n in re.findall(r"(?:#|/issues/)(\d+)\b", text)}
    me = gh("api", "user", "--jq", ".login").strip()
    claims = {}
    for mine in (["--label", f"by:{me}"], ["--assignee", "@me"]):
        for i in json.loads(gh("issue", "list", "--repo", REPO, *mine, "--label", "task",
                               "--state", "open", "--limit", "200", "--json", "number,title,labels")):
            claims[i["number"]] = i
    for i in list(claims.values()):  # the goals of a project need no pull request yet
        if any(l["name"] == "project" for l in i["labels"]):
            for n in gh("api", "--paginate", f"repos/{REPO}/issues/{i['number']}/sub_issues?per_page=100",
                        "--jq", ".[].number").split():
                claims.pop(int(n), None)
    for _, i in sorted(claims.items()):
        if i["number"] not in mentioned:
            print(f"#{i['number']}\t{i['title']}\tclaimed, but no open pull request of yours mentions it")


if __name__ == "__main__":
    main()
