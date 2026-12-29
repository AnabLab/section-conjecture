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
# Dependencies are fetched there (`lake exe cache get`), patched with
# scripts/patch-oai-deps.sh and completed from the published dependency cache
# (scripts/cache-get.sh), so that new outputs fit to it. Only the build outputs (.lake/build of the
# project and of each dependency, except Mathlib's, which comes from the
# cache) are copied back, also when some targets fail. DO_ARCHIVE keeps the
# archive (and the build log next to it) at the given path. Choose a size with
# enough disk: the dependencies with Mathlib take about 20 GB, and compiled
# openai/math modules about 3 GB per thousand. A full disk stops the build.
#
# Environment overrides:
#   DO_SIZE    droplet size slug      (default c-32: 32 vCPU, 64 GB)
#   DO_REGION  region                 (default nyc3)
#   DO_IMAGE   image                  (default ubuntu-24-04-x64)
#   DO_LIMIT   remote build time limit (default 3h; use Nh or Nm)
#   DO_BUDGET  total droplet budget in USD for the project (default 200)
#   DO_LEDGER  spending ledger shared by all agents on this machine
#              (default ~/.section-conjecture-droplets.tsv)
#
# Budget guard: every droplet run is appended to the ledger with its cost,
# billed conservatively as whole hours at the size's hourly price. The script
# refuses to start if the ledger total plus the worst case of this run
# (DO_LIMIT plus 30 min of setup and copying) would exceed DO_BUDGET.
set -euo pipefail

size="${DO_SIZE:-c-32}"
region="${DO_REGION:-nyc3}"
image="${DO_IMAGE:-ubuntu-24-04-x64}"
limit="${DO_LIMIT:-3h}"
budget="${DO_BUDGET:-200}"
ledger="${DO_LEDGER:-$HOME/.section-conjecture-droplets.tsv}"
root="$(cd "$(dirname "$0")/.." && pwd)"
targets=("$@")

command -v doctl >/dev/null || { echo "doctl not found" >&2; exit 1; }
doctl account get >/dev/null || { echo "doctl is not authenticated" >&2; exit 1; }

# Warn about droplets left over from earlier runs: they cost money.
leftover="$(doctl compute droplet list --tag-name sc-build --format ID,Name --no-header || true)"
if [ -n "$leftover" ]; then
  echo "!! droplets tagged sc-build already exist; delete them if they are stale:" >&2
  echo "$leftover" >&2
fi

case "$limit" in
  *h) limit_min=$(( ${limit%h} * 60 )) ;;
  *m) limit_min=${limit%m} ;;
  *) echo "DO_LIMIT must look like 3h or 90m" >&2; exit 1 ;;
esac
price="$(doctl compute size list --format Slug,PriceHourly --no-header \
  | awk -v s="$size" '$1 == s { print $2 }')"
[ -n "$price" ] || { echo "unknown droplet size $size" >&2; exit 1; }
[ -f "$ledger" ] || printf 'name\tsize\tstart\tend\tminutes\tcost_usd\n' > "$ledger"
spent="$(awk -F'\t' 'NR > 1 { t += $6 } END { printf "%.2f", t + 0 }' "$ledger")"
worst="$(awk -v p="$price" -v m="$limit_min" 'BEGIN {
  h = int((m + 30 + 59) / 60); printf "%.2f", h * p }')"
if awk -v a="$spent" -v b="$worst" -v c="$budget" 'BEGIN { exit !(a + b > c) }'; then
  echo "!! budget guard: spent \$$spent + worst case \$$worst > budget \$$budget" >&2
  exit 1
fi
echo ">> budget: spent \$$spent of \$$budget; this run at most \$$worst ($size at \$$price/h)"

name="sc-build-$(date +%Y%m%d-%H%M%S)"
tmp="$(mktemp -d)"
droplet_id=""
key_id=""
start="$(date +%s)"

# Write the ledger entry; afterwards the droplet counts as gone.
record_droplet() {
  local end minutes cost
  if [ -n "$droplet_id" ]; then
    droplet_id=""
    end="$(date +%s)"
    minutes=$(( (end - start + 59) / 60 ))
    cost="$(awk -v p="$price" -v m="$minutes" 'BEGIN {
      h = int((m + 59) / 60); if (h < 1) h = 1; printf "%.2f", h * p }')"
    printf '%s\t%s\t%s\t%s\t%s\t%s\n' "$name" "$size" \
      "$(date -u -d "@$start" +%FT%TZ)" "$(date -u -d "@$end" +%FT%TZ)" \
      "$minutes" "$cost" >> "$ledger"
    echo ">> droplet time: $minutes min, cost at most \$$cost (ledger: $ledger)"
  fi
}

cleanup() {
  status=$?
  if [ -n "$droplet_id" ]; then
    echo ">> destroying droplet $name ($droplet_id)"
    doctl compute droplet delete -f "$droplet_id" \
      || echo "!! FAILED to delete droplet $droplet_id; delete it by hand" >&2
    record_droplet
  fi
  if [ -n "$key_id" ]; then
    doctl compute ssh-key delete -f "$key_id" || true
  fi
  rm -rf "$tmp"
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
  apt-get -qq update && apt-get -qq install -y git curl rsync python3 zstd >/dev/null
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain none >/dev/null'

echo ">> copying sources to $root"
printf -v quoted_root '%q' "$root"
remote "mkdir -p $quoted_root"
rsync -az --exclude /.lake/ -e "ssh ${ssh_opts[*]}" "$root/" "root@$ip:$root/"

echo ">> building: ${targets[*]:-(default targets)}"
# The build runs detached and is polled, so a dropped connection doesn't end it.
cat > "$tmp/build.sh" <<REMOTE
export PATH=\$HOME/.elan/bin:\$PATH
$(declare -p root limit targets)
cd "\$root" || exit 1
{ scripts/fetch-stacks.sh && lake exe cache get && scripts/patch-oai-deps.sh && scripts/cache-get.sh; } > /root/setup.log 2>&1 \\
  || { echo setup-failed > /root/exit-code; exit 1; }
timeout "\$limit" lake build "\${targets[@]}" > /root/build.log 2>&1
echo \$? > /root/exit-code
REMOTE
scp -q "${ssh_opts[@]}" "$tmp/build.sh" "root@$ip:/root/build.sh"
remote "rm -f /root/exit-code; touch /root/build.log
  setsid nohup bash /root/build.sh > /dev/null 2>&1 < /dev/null &"
deadline=$(( $(date +%s) + (limit_min + 20) * 60 ))
code=""
while [ -z "$code" ] && [ "$(date +%s)" -lt "$deadline" ]; do
  sleep "${DO_POLL:-60}"
  code="$(remote 'cat /root/exit-code 2>/dev/null || true' || true)"
  [ -n "$code" ] || remote "date -u +%T; grep -oE '\[[0-9]+/[0-9]+\]' /root/build.log | tail -1
    echo \"errors: \$(grep -c '^✖' /root/build.log), free: \$(free -g | awk 'NR == 2 { print \$7 }') GiB\"
    df --output=avail -BG / | awk 'NR == 2 { print \"disk: \" \$1; if (\$1 + 0 < 5) print \"!! DISK ALMOST FULL\" }'" \
    2>/dev/null | paste -sd' ' || true
done
if [ "$code" = setup-failed ]; then remote 'tail -20 /root/setup.log'; exit 1; fi
remote "grep -E '^(error|✖|Build completed|Some required)' /root/build.log | sort | uniq -c \
  | sort -rn | head -60" || true
echo "lake build exited with ${code:-(no answer before the deadline)}"

# Whatever was built comes back, even if some target failed or time ran out.
echo ">> copying build artifacts back"
remote "set -euo pipefail; pkill -x lake || true; cd $quoted_root && find .lake -type d -path '*/.lake/build' -prune \
  ! -path '.lake/packages/mathlib/*' -print0 > /root/builds
  tar -cf - --null -T /root/builds | zstd -q -T0 -6 -o /root/builds.tar.zst; ls -l /root/builds.tar.zst"
archive="${DO_ARCHIVE:-$tmp/builds.tar.zst}"
scp -q "${ssh_opts[@]}" "root@$ip:/root/builds.tar.zst" "$archive"
scp -q "${ssh_opts[@]}" "root@$ip:/root/build.log" "$archive.log" || true
# If this fails, the EXIT trap tries again.
if doctl compute droplet delete -f "$droplet_id"; then
  echo ">> droplet deleted; unpacking here"
  record_droplet
fi
# Other builds on this machine must not run while the files change.
flock /tmp/section-conjecture-build.lock nice -n 10 bash -c \
  'zstd -q -dc "$1" | tar -xf - -C "$2"' _ "$archive" "$root"
echo ">> done"
