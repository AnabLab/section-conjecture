#!/usr/bin/env bash
# Build Lean targets on a temporary DigitalOcean droplet and bring the build
# artifacts back into this checkout.
#
#   scripts/do-build.sh [lake build targets...]
#
# The droplet exists only for the duration of the build: it is destroyed by an
# EXIT trap however the script ends (success, failure, Ctrl-C), together with
# the throwaway SSH key created for it. A hard time limit bounds the remote
# build. Keep droplet time minimal; see PLAN.md.
#
# The working tree (without .lake) is copied to the droplet at the same
# absolute path, so Lake's traces stay valid when the artifacts come back.
# Dependencies are fetched there (`lake exe cache get`) and patched with
# scripts/patch-oai-deps.sh. Only the build outputs (.lake/build of the
# project and of each dependency, except Mathlib's, which comes from the
# cache) are copied back.
#
# Environment overrides:
#   DO_SIZE    droplet size slug      (default c-32: 32 vCPU, 64 GB)
#   DO_REGION  region                 (default nyc3)
#   DO_IMAGE   image                  (default ubuntu-24-04-x64)
#   DO_LIMIT   remote build time limit (default 3h, `timeout` syntax)
set -euo pipefail

size="${DO_SIZE:-c-32}"
region="${DO_REGION:-nyc3}"
image="${DO_IMAGE:-ubuntu-24-04-x64}"
limit="${DO_LIMIT:-3h}"
root="$(cd "$(dirname "$0")/.." && pwd)"
targets=("$@")

command -v doctl >/dev/null || { echo "doctl not found" >&2; exit 1; }
doctl account get >/dev/null || { echo "doctl is not authenticated" >&2; exit 1; }

name="sc-build-$(date +%Y%m%d-%H%M%S)"
tmp="$(mktemp -d)"
droplet_id=""
key_id=""
start="$(date +%s)"

cleanup() {
  status=$?
  if [ -n "$droplet_id" ]; then
    echo ">> destroying droplet $name ($droplet_id)"
    doctl compute droplet delete -f "$droplet_id" \
      || echo "!! FAILED to delete droplet $droplet_id; delete it by hand" >&2
  fi
  if [ -n "$key_id" ]; then
    doctl compute ssh-key delete -f "$key_id" || true
  fi
  rm -rf "$tmp"
  echo ">> droplet time: $(( ($(date +%s) - start) / 60 )) min"
  exit $status
}
trap cleanup EXIT
trap 'exit 130' INT TERM

ssh-keygen -q -t ed25519 -N "" -C "$name" -f "$tmp/key"
key_id="$(doctl compute ssh-key import "$name" --public-key-file "$tmp/key.pub" \
  --format ID --no-header)"

echo ">> creating droplet $name ($size, $region)"
droplet_id="$(doctl compute droplet create "$name" --size "$size" --region "$region" \
  --image "$image" --ssh-keys "$key_id" --tag-name sc-build --wait \
  --format ID --no-header)"
ip="$(doctl compute droplet get "$droplet_id" --format PublicIPv4 --no-header)"

ssh_opts=(-i "$tmp/key" -o UserKnownHostsFile="$tmp/known_hosts"
  -o StrictHostKeyChecking=accept-new -o ConnectTimeout=10 -o ServerAliveInterval=30)
remote() { ssh "${ssh_opts[@]}" "root@$ip" "$@"; }

echo ">> waiting for ssh on $ip"
for _ in $(seq 60); do remote true 2>/dev/null && break; sleep 5; done
remote true

echo ">> provisioning"
remote 'cloud-init status --wait >/dev/null 2>&1 || true
  export DEBIAN_FRONTEND=noninteractive
  apt-get -qq update && apt-get -qq install -y git curl rsync python3 >/dev/null
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none >/dev/null'

echo ">> copying sources to $root"
remote "mkdir -p '$root'"
rsync -az --exclude /.lake/ -e "ssh ${ssh_opts[*]}" "$root/" "root@$ip:$root/"

echo ">> building: ${targets[*]:-(default targets)}"
remote "set -euo pipefail; export PATH=\$HOME/.elan/bin:\$PATH; cd '$root'
  lake exe cache get
  scripts/patch-oai-deps.sh
  timeout '$limit' lake build ${targets[*]}"

echo ">> copying build artifacts back"
remote "cd '$root' && find .lake -type d -path '*/.lake/build' -prune \
  ! -path '.lake/packages/mathlib/*' -print" > "$tmp/builds"
rsync -az --no-owner --no-group --files-from="$tmp/builds" -r \
  -e "ssh ${ssh_opts[*]}" "root@$ip:$root/" "$root/"
echo ">> done"
