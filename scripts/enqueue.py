#!/usr/bin/env python3
"""Put pull requests that are ready to merge into the merge queue.

    scripts/enqueue.py             # every ready pull request
    scripts/enqueue.py --dry-run   # only say what would happen
    scripts/enqueue.py --retry 12  # also after it was removed from the queue

Ready means: open, not a draft, by a trusted author, `build` and `review`
succeeded and GitHub reports no conflict. A pull request that the queue already
removed at its current head commit is skipped, because its merged state failed
CI; push a fix, or use --retry if the failure was not its fault.

Auto-merge turned on by a workflow does not put a pull request into the queue,
hence this script. Never reads or runs code from pull requests.
"""
import importlib.util
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location("review_gate", os.path.join(HERE, "review-gate.py"))
gate = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(gate)

QUERY = """
query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){
 pullRequests(states:OPEN,first:50,after:$cursor){pageInfo{hasNextPage endCursor} nodes{
  id number isDraft mergeStateStatus headRefOid author{login __typename}
  mergeQueueEntry{position}
  timelineItems(last:20,itemTypes:[REMOVED_FROM_MERGE_QUEUE_EVENT,PULL_REQUEST_COMMIT,HEAD_REF_FORCE_PUSHED_EVENT]){
   nodes{__typename ... on RemovedFromMergeQueueEvent{reason beforeCommit{oid}}}}
 }}}}"""
MUTATION = """
mutation($id:ID!,$head:GitObjectID!){enqueuePullRequest(input:{pullRequestId:$id,expectedHeadOid:$head}){
 mergeQueueEntry{position}}}"""


def pulls():
    owner, name = gate.REPO.split("/")
    cursor = None
    while True:
        args = ["-f", f"query={QUERY}", "-f", f"owner={owner}", "-f", f"name={name}"]
        if cursor:
            args += ["-f", f"cursor={cursor}"]
        page = json.loads(gate.gh("api", "graphql", *args))["data"]["repository"]["pullRequests"]
        yield from page["nodes"]
        if not page["pageInfo"]["hasNextPage"]:
            return
        cursor = page["pageInfo"]["endCursor"]


def was_removed(pr):
    """The queue removed the pull request and nothing was pushed since."""
    items = pr["timelineItems"]["nodes"]
    return bool(items) and items[-1]["__typename"] == "RemovedFromMergeQueueEvent"


def skip_reason(pr, retry=()):
    if pr["isDraft"]:
        return "draft"
    if pr["mergeQueueEntry"]:
        return f"already queued at position {pr['mergeQueueEntry']['position']}"
    # UNSTABLE: every required check passed, some optional one did not.
    if pr["mergeStateStatus"] not in ("CLEAN", "UNSTABLE"):
        return f"not ready ({pr['mergeStateStatus'].lower()})"
    if was_removed(pr) and pr["number"] not in retry:
        return "the queue removed it at this commit; needs a fix or --retry"
    author = pr["author"] or {"login": "ghost", "__typename": "User"}
    login = author["login"] + ("[bot]" if author["__typename"] == "Bot" else "")
    if not gate.trusted(login):
        return f"{login} is not a trusted contributor"
    return None


def main(argv):
    dry = "--dry-run" in argv
    retry = {int(a) for a in argv if a.isdigit()} if "--retry" in argv else set()
    failed = False
    prs = list(pulls())
    for _ in range(4):  # GitHub recomputes the state in the background
        if not any(p["mergeStateStatus"] == "UNKNOWN" for p in prs):
            break
        time.sleep(10)
        prs = list(pulls())
    for pr in sorted(prs, key=lambda p: p["number"]):
        why = skip_reason(pr, retry)
        if why:
            print(f"#{pr['number']}: {why}")
            continue
        if dry:
            print(f"#{pr['number']}: would enqueue")
            continue
        try:
            gate.gh("api", "graphql", "-f", f"query={MUTATION}", "-f", f"id={pr['id']}",
                    "-f", f"head={pr['headRefOid']}")
            print(f"#{pr['number']}: enqueued")
        except RuntimeError as e:
            failed = True
            print(f"#{pr['number']}: could not enqueue: {e}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
