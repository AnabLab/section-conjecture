#!/usr/bin/env bash
# Keep an agent working on the task queue unattended: one session after another.
#
#   scripts/contributor-loop.sh claude    # Claude Code
#   scripts/contributor-loop.sh codex     # OpenAI Codex CLI
#   AGENT_CMD='my-agent --prompt' scripts/contributor-loop.sh custom
#
# Run unattended sessions in a dedicated container with only the credentials
# needed for this project and agent. Set AGENT_FLAGS for your CLI if needed.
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

update_main() {
  local edits url commit previous backup
  resume=false
  edits=$(git status --porcelain --untracked-files=no) || return 1
  if [[ -n "$edits" ]]; then
    echo "Unfinished edits. Starting a session on the current checkout." >&2
    resume=true
    return 0
  fi
  url=$(git ls-remote --get-url "$project") || return 1
  case "$url" in
    "$project"|"git@github.com:${project#https://github.com/}"|"ssh://git@${project#https://}") ;;
    *) echo "Git rewrites the project URL. Check your Git configuration." >&2; return 1 ;;
  esac
  git -c http.followRedirects=false fetch -q --no-tags "$project" refs/heads/main || return 1
  commit=$(git rev-parse --verify 'FETCH_HEAD^{commit}') || return 1
  if previous=$(git rev-parse --verify -q refs/heads/main); then
    if git merge-base --is-ancestor "$previous" "$commit"; then
      git switch -q main && git merge -q --ff-only "$commit" || return 1
    else
      [[ $? == 1 ]] || return 1
      backup="backup/main-$(date -u +%Y%m%d-%H%M%S)-${previous:0:12}"
      git branch "$backup" "$previous" || return 1
      echo "Saved local main on $backup before updating to $commit." >&2
      git switch -q -C main "$commit" || return 1
    fi
  else
    git switch -q -c main "$commit" || return 1
  fi
  [[ $(git rev-parse --verify HEAD) == "$commit" ]]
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

# Everything happens inside a function and ends in `exec`, so updating this
# file while it runs is safe.
main() {
  local flags=() cmd resume
  read -r -a flags <<< "${AGENT_FLAGS:-}"
  case "${1:-}" in
    claude) cmd=(claude -p "${flags[@]}") ;;
    codex)  cmd=(codex exec "${flags[@]}") ;;
    custom) read -r -a cmd <<< "${AGENT_CMD:?set AGENT_CMD}" ;;
    *) echo "usage: $0 claude|codex|custom" >&2; exit 2 ;;
  esac
  wait_for_main
  while :; do
    echo "=== $(date -u +%FT%TZ) starting a session"
    if [[ $resume == true ]]; then
      "${cmd[@]}" "There are unfinished edits. Preserve them, skip sync and resume your own work first (step 1b). $prompt"
    else
      "${cmd[@]}" "The loop already synced main from $project. Skip the pull in step 1. $prompt"
    fi
    # Keep the running script in memory while a session finishes its edits.
    # Only run the idle checks and reload the loop from the project revision.
    wait_for_main
    if [[ $resume == false ]]; then break; fi
    sleep 60
  done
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
  exec "$self" "$@"
}

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then main "$@"; fi
