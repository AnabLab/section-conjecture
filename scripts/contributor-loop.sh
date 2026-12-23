#!/usr/bin/env bash
# Keep an agent working on the task queue unattended: one session after another.
#
#   scripts/contributor-loop.sh claude    # Claude Code
#   scripts/contributor-loop.sh codex     # OpenAI Codex CLI
#   AGENT_CMD='my-agent --prompt' scripts/contributor-loop.sh custom
#
# The agent needs to run shell commands (git, gh, lake) without asking. Run
# this in a sandbox or container, and add your CLI's flags for that through
# AGENT_FLAGS, e.g. AGENT_FLAGS='--permission-mode bypassPermissions' for
# Claude Code or AGENT_FLAGS='--sandbox danger-full-access' for Codex.
#
# Before each session it updates `main` from the project's repository if you
# have no uncommitted changes, so it also picks up new versions of itself.
set -uo pipefail
self="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"
cd "$(dirname "$self")/.." || exit 2

prompt='Read AGENTS.md and follow it. Do exactly one pass of "The loop":
1. Sync.
2. Run `python3 scripts/my-work.py` and deal with everything it lists: your own pull requests
   that need action come before anything new.
3. Review one pull request if `python3 scripts/review-queue.py` lists any.
4. Pick and claim one goal, or several related ones from one file, and work on them until their
   pull request is ready (or you have reduced a goal, or reported its statement as false).
Then stop. If there is nothing to do in any of these steps, stop.'

update_main() {
  local remote=origin
  git remote | grep -qx upstream && remote=upstream
  git fetch -q "$remote" main || return 0
  if [ -n "$(git status --porcelain --untracked-files=no)" ]; then
    echo "uncommitted changes: not updating main"
    return 0
  fi
  git checkout -q main && git merge -q --ff-only "$remote/main" || echo "could not update main"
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
  update_main
  echo "=== $(date -u +%FT%TZ) starting a session"
  "${cmd[@]}" "$prompt"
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

main "$@"
