#!/usr/bin/env python3
"""Keep the labels of work items up to date (run by maintenance.yml).

A work item is an issue with the label `work-item`: a definition to build or a
statement to formulate, where main has no `sorry` for sync-issues.py to track yet.
Maintainers create these issues by hand, with the labels `task` and `work-item`,
`priority` if phase 1 needs the item, and an area. Contributors claim them like goals.

What an item waits for is recorded with GitHub's own "blocked by" links:

    gh api -X POST repos/OWNER/REPO/issues/N/dependencies/blocked_by -F issue_id=ID

ID is the `id` of the blocking issue (gh api repos/OWNER/REPO/issues/M --jq .id).
This script does the rest:

- An item closes when a pull request that says `closes #N` has landed. (GitHub doesn't
  do it, because goals close only when their `sorry` is gone from main.) GitHub also marks
  a pull request as merged whose commits came to main with another one, like the parts of
  a stack. That counts if its author is a maintainer or a trusted contributor. Any other
  pull request has to go through the merge queue itself.
- An unclaimed item is `blocked` while a blocker is open. Once unblocked it is
  `available` unless a maintainer has marked it `reserved`.

Goals need none of this: a goal on main can be proved whatever else is open.
"""
import json
import os
import subprocess

import contributors

REPO = os.environ.get("GITHUB_REPOSITORY", "AnabLab/section-conjecture")
QUERY = """query($owner:String!,$name:String!,$endCursor:String){repository(owner:$owner,name:$name){
 issues(labels:["work-item"],states:OPEN,first:20,after:$endCursor){
  pageInfo{hasNextPage endCursor}
  nodes{number labels(first:50){nodes{name}}
   blockedBy(first:50){nodes{number state}}
   closedByPullRequestsReferences(first:20,includeClosedPrs:true){nodes{number merged author{login __typename}
    timelineItems(last:1,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT]){nodes{
     ... on RemovedFromMergeQueueEvent{reason}}}}}}}}}"""


def gh(*args):
    return subprocess.run(["gh", *args], check=True, capture_output=True, text=True).stdout


def landed(pr):
    """Has it come to main through the merge queue, as itself (then it left the queue as `merged`) or with
    another one? The second counts only for a maintainer or a trusted contributor."""
    if not pr["merged"] or any(e["reason"] == "merged" for e in pr["timelineItems"]["nodes"]):
        return pr["merged"]
    author = pr["author"] or {"login": "ghost", "__typename": "User"}
    try:
        return contributors.trusted(author["login"] + ("[bot]" if author["__typename"] == "Bot" else ""))
    except contributors.Unanswered as e:  # only this item waits
        print(f"#{pr['number']}: {e}")
        return False


def plan(items):
    """What to do: ({item: pull request that finished it}, [(item, label to add, label to
    remove, open blockers)]). An item that closes now blocks nothing any more.
    If the label to add is None, only remove the listed labels."""
    done = {}
    for i in items:
        merged = [p["number"] for p in i["closedByPullRequestsReferences"]["nodes"] if landed(p)]
        if merged:
            done[i["number"]] = max(merged)
    changes = []
    for i in items:
        labels = {l["name"] for l in i["labels"]["nodes"]}
        if i["number"] in done or any(l == "claimed" or l.startswith("by:") for l in labels):
            continue
        waits = sorted(b["number"] for b in i["blockedBy"]["nodes"]
                       if b["state"] == "OPEN" and b["number"] not in done)
        if not waits and "reserved" in labels:
            stale = labels & {"available", "blocked"}
            if stale:
                changes.append((i["number"], None, ",".join(sorted(stale)), waits))
            continue
        want, other = ("blocked", "available") if waits else ("available", "blocked")
        if want not in labels or other in labels:
            changes.append((i["number"], want, other, waits))
    return done, changes


def main():
    owner, name = REPO.split("/")
    out = gh("api", "graphql", "--paginate", "-f", f"query={QUERY}", "-f", f"owner={owner}",
             "-f", f"name={name}", "--jq", ".data.repository.issues.nodes[]")
    done, changes = plan([json.loads(l) for l in out.split("\n") if l.strip()])
    for n, pr in sorted(done.items()):
        gh("issue", "close", str(n), "--repo", REPO, "--comment", f"Done in #{pr}. Closing.")
        print(f"closed #{n} (#{pr})")
    for n, add, remove, waits in changes:
        args = ["--add-label", add] if add else []
        gh("issue", "edit", str(n), "--repo", REPO, *args, "--remove-label", remove)
        print(f"#{n}: {add or 'reserved'}" + (f", waits for {', '.join(f'#{w}' for w in waits)}" if waits else ""))


if __name__ == "__main__":
    main()
