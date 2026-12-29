#!/usr/bin/env bash
# Keep an agent working on the task queue unattended: one session after another.
#
#   scripts/contributor-loop.sh claude    # Claude Code
#   scripts/contributor-loop.sh codex     # OpenAI Codex CLI
#   AGENT_CMD='my-agent --prompt' scripts/contributor-loop.sh custom
#
# Run unattended sessions in a dedicated container with only the credentials
# needed for this project and agent. Set AGENT_FLAGS for your CLI if needed.
# For an isolated container only, for example
#   AGENT_FLAGS='--permission-mode bypassPermissions' scripts/contributor-loop.sh claude
#   AGENT_FLAGS='--sandbox danger-full-access' scripts/contributor-loop.sh codex
# Start from main. The loop fetches from the project, even in a fork.
# Unfinished edits go directly to the next session for completion.
set -uo pipefail
self="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")"
cd "$(dirname "$self")/.." || exit 2

# shellcheck disable=SC2016 # The agent receives literal Markdown.
prompt='Read AGENTS.md and follow it. Do exactly one pass of "The loop":
1. Follow the sync or resume direction at the start of this session.
2. Run `python3 scripts/my-work.py` and deal with everything it lists: your own pull requests
   that need action come before anything new.
3. Review one pull request if `python3 scripts/review-queue.py` lists any.
4. Pick and claim one goal, or several related ones from one file, and work on them until their
   pull request is ready (or you have reduced a goal, or reported its statement as false).
Then stop. If there is nothing to do in any of these steps, stop.'

# Use the canonical repository even in forks with no upstream remote.
project=https://github.com/AnabLab/section-conjecture.git

# Keep a name for commits that a switch to the project's main could leave behind.
save_commit() {
  local kind=$1 sha=$2 name
  name=$(git for-each-ref --points-at="$sha" --count=1 --format='%(refname:short)' \
    "refs/heads/$kind-backup-*") || return 1
  if [[ ! $name =~ ^$kind-backup-[0-9]{8}-[0-9]{6}-[0-9a-f]{12}$ ]]; then
    name="$kind-backup-$(date -u +%Y%m%d-%H%M%S)-${sha:0:12}"
    git branch "$name" "$sha" || return 1
  fi
  echo "Saved $kind on $name." >&2
  saved="${saved} Saved $kind on $name."
}

switch_to_main() {
  local commit=$1 remote url previous
  # Update the usual tracking refs for the project, never those for a fork.
  for remote in origin upstream; do
    url=$(git config --get "remote.$remote.url") || continue
    url=$(printf '%s' "$url" | LC_ALL=C tr '[:upper:]' '[:lower:]')
    case "${url%.git}" in
      https://github.com/anablab/section-conjecture|git@github.com:anablab/section-conjecture|ssh://git@github.com/anablab/section-conjecture)
        git update-ref --no-deref "refs/remotes/$remote/main" "$commit" || return 1 ;;
    esac
  done
  if ! git symbolic-ref -q HEAD >/dev/null; then
    previous=$(git rev-parse --verify HEAD) || return 1
    save_commit detached "$previous" || return 1
  fi
  if previous=$(git rev-parse --verify -q refs/heads/main); then
    if git merge-base --is-ancestor "$previous" "$commit"; then
      git switch -q main && git merge -q --ff-only "$commit" || return 1
    else
      [[ $? == 1 ]] || return 1
      save_commit main "$previous" || return 1
      git switch -q -C main "$commit" || return 1
    fi
  else
    git switch -q -c main "$commit" || return 1
  fi
  [[ $(git rev-parse --verify HEAD) == "$commit" ]]
}

update_main() {
  local edits ref=refs/contributor-loop/main commit
  saved=
  resume=blocked
  edits=$(git status --porcelain --untracked-files=no) || return 0
  if [[ -n "$edits" ]]; then
    resume=true
    return 0
  fi
  # Only a failed fetch waits. Leave local checkout problems to a session.
  git -c http.followRedirects=false fetch -q --no-tags --no-write-fetch-head \
    "$project" "+refs/heads/main:$ref" || return 1
  commit=$(git rev-parse --verify "$ref^{commit}") || return 0
  if switch_to_main "$commit"; then resume=false; fi
}

wait_for_main() {
  until update_main; do
    echo "Retrying the project update in five minutes." >&2
    sleep 300 || exit 1
  done
}

count() { local out; out="$("$@" 2>/dev/null)" || { echo 1; return; }; grep -c . <<< "$out"; }

# True when there is no goal to claim, no pull request to review and no work of our own.
idle() {
  [ "$(count python3 scripts/tasks.py)" = 0 ] && [ "$(count python3 scripts/review-queue.py)" = 0 ] \
    && [ "$(count python3 scripts/my-work.py)" = 0 ]
}

pause() {
  if idle; then
    # Nothing to do: look again every 5 minutes without starting the agent, so that new goals
    # (for example from a reduction that just merged) are taken soon. Start anyway after 30.
    for _ in 1 2 3 4 5 6; do
      sleep 300
      idle || break
    done
  else
    sleep 60
  fi
}

# Everything happens inside a function and ends in `exec`, so updating this
# file while it runs is safe.
main() {
  local flags=() cmd resume saved direction last=${LOOP_SAVED:-}
  unset LOOP_SAVED
  read -r -a flags <<< "${AGENT_FLAGS:-}"
  case "${1:-}" in
    claude) cmd=(claude -p ${flags[@]+"${flags[@]}"}) ;;
    codex)  cmd=(codex exec ${flags[@]+"${flags[@]}"}) ;;
    custom) read -r -a cmd <<< "${AGENT_CMD:?set AGENT_CMD}" ;;
    *) echo "usage: $0 claude|codex|custom" >&2; exit 2 ;;
  esac
  wait_for_main
  while :; do
    echo "=== $(date -u +%FT%TZ) starting a session"
    case $resume in
      true) direction="There are unfinished edits. Preserve them, skip sync and resume your own work first (step 1b)." ;;
      blocked) direction="Could not switch to main. Sort out the checkout without discarding work, then sync from $project." ;;
      false) direction="The loop already synced main from $project. Skip the pull in step 1." ;;
    esac
    "${cmd[@]}" "$direction$last$saved $prompt"
    last=
    wait_for_main
    pause
    # Reload only after a successful update. Keep this loop for unfinished edits.
    if [[ $resume == false ]]; then
      if [[ -x $self && ! -L $self ]] &&
          git diff --quiet refs/contributor-loop/main -- scripts/contributor-loop.sh; then
        break
      fi
      resume=blocked
    fi
  done
  export LOOP_SAVED="$saved"
  exec "$self" "$@"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then main "$@"; fi
