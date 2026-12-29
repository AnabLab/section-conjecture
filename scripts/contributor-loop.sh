#!/usr/bin/env bash
# Keep an agent working on the task queue unattended: one session after another.
#
#   scripts/contributor-loop.sh claude    # Claude Code
#   scripts/contributor-loop.sh codex     # OpenAI Codex CLI
#   AGENT_CMD='my-agent --prompt' scripts/contributor-loop.sh custom
#
# Run unattended sessions in a dedicated container with only the credentials
# needed for this project and agent. Set AGENT_FLAGS for your CLI if needed.
# Start from main in a direct clone or a fork with the project as upstream.
# The loop waits for a clean fast-forward before running a session.
set -uo pipefail
self="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/$(basename "${BASH_SOURCE[0]}")"
cd "$(dirname "$self")/.." || exit 2

# shellcheck disable=SC2016 # The agent receives literal Markdown.
prompt='Read AGENTS.md and follow it. Do exactly one pass of "The loop":
1. Sync.
2. Run `python3 scripts/my-work.py` and deal with everything it lists: your own pull requests
   that need action come before anything new.
3. Review one pull request if `python3 scripts/review-queue.py` lists any.
4. Pick and claim one goal, or several related ones from one file, and work on them until their
   pull request is ready (or you have reduced a goal, or reported its statement as false).
Then stop. If there is nothing to do in any of these steps, stop.'

project_url='^(https://github\.com(:443)?/|git@github\.com:|ssh://git@github\.com(:22)?/|ssh://git@ssh\.github\.com:443/)anablab/section-conjecture(\.git)?/?$'

# Check the effective fetch URL, including any Git URL rewrites. A fork
# normally calls the project upstream. A direct clone calls it origin.
project_remote() {
  local name url
  for name in upstream origin; do
    url=$(git remote get-url "$name" 2>/dev/null) || continue
    if [[ $(printf '%s' "$url" | LC_ALL=C tr '[:upper:]' '[:lower:]') =~ $project_url ]]; then
      echo "$name"
      return 0
    fi
  done
  echo "Expected an upstream or origin for github.com/AnabLab/section-conjecture." >&2
  return 1
}

update_main() {
  local remote edits commit
  remote=$(project_remote) || return 1
  edits=$(git status --porcelain --untracked-files=no) || return 1
  if [[ -n "$edits" ]]; then
    echo "Uncommitted changes. Finish or save your work before resuming." >&2
    return 1
  fi
  git -c http.followRedirects=false fetch -q --no-tags "$remote" \
    "refs/heads/main:refs/remotes/$remote/main" || return 1
  commit=$(git rev-parse --verify 'FETCH_HEAD^{commit}') || return 1
  if git show-ref --verify --quiet refs/heads/main; then
    git merge-base --is-ancestor refs/heads/main "$commit" || {
      echo "Local main has commits outside the project's main." >&2
      return 1
    }
    git switch -q main && git merge -q --ff-only "$commit" || return 1
  else
    git switch -q -c main --track "$remote/main" || return 1
  fi
  [[ $(git rev-parse --verify HEAD) == "$commit" ]]
}

wait_for_main() {
  until update_main; do
    echo "Waiting five minutes for a clean update from the project." >&2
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
  local flags=() cmd
  read -r -a flags <<< "${AGENT_FLAGS:-}"
  case "${1:-}" in
    claude) cmd=(claude -p "${flags[@]}") ;;
    codex)  cmd=(codex exec "${flags[@]}") ;;
    custom) read -r -a cmd <<< "${AGENT_CMD:?set AGENT_CMD}" ;;
    *) echo "usage: $0 claude|codex|custom" >&2; exit 2 ;;
  esac
  wait_for_main
  echo "=== $(date -u +%FT%TZ) starting a session"
  "${cmd[@]}" "$prompt"
  # The agent may have finished on a topic branch. Run the idle checks
  # and restart the loop only from the project revision.
  wait_for_main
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
