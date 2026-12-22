#!/usr/bin/env bash
# Keep an agent working on the task queue unattended: one task per session.
#
#   scripts/contributor-loop.sh claude    # Claude Code
#   scripts/contributor-loop.sh codex     # OpenAI Codex CLI
#   AGENT_CMD='my-agent --prompt' scripts/contributor-loop.sh custom
#
# The agent needs to run shell commands (git, gh, lake) without asking. Run
# this in a sandbox or container, and add your CLI's flags for that through
# AGENT_FLAGS, e.g. AGENT_FLAGS='--permission-mode bypassPermissions' for
# Claude Code or AGENT_FLAGS='--sandbox danger-full-access' for Codex.
set -uo pipefail
cd "$(dirname "$0")/.."

prompt='Read AGENTS.md and follow it. Do exactly one pass of "The loop": sync, review one
pull request if any awaits review (step 1b), then pick and claim one task and work on it
until its pull request is ready (or you have reduced the goal, or reported its statement as
false). Then stop. If there is nothing to review and no task is available, stop.'

case "${1:-}" in
  claude) cmd=(claude -p ${AGENT_FLAGS:-}) ;;
  codex)  cmd=(codex exec ${AGENT_FLAGS:-}) ;;
  custom) read -r -a cmd <<< "${AGENT_CMD:?set AGENT_CMD}" ;;
  *) echo "usage: $0 claude|codex|custom" >&2; exit 2 ;;
esac

while true; do
  echo "=== $(date -u +%FT%TZ) starting a session"
  "${cmd[@]}" "$prompt"
  open=$(gh issue list -R AnabLab/section-conjecture --label task --label available \
    --json number --jq length 2>/dev/null || echo 1)
  reviews=$(python3 scripts/review-queue.py 2>/dev/null | wc -l || echo 1)
  if [ "$open" = "0" ] && [ "$reviews" = "0" ]; then sleep 1800; else sleep 60; fi
done
