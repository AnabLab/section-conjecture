#!/usr/bin/env bash
# Install the same elan release in CI and in a new contributor checkout.
# Update the release and all SHA-256 digests together.
set -euo pipefail

version=v4.5.0
case "$(uname -s)-$(uname -m)" in
  Linux-x86_64) asset=x86_64-unknown-linux-gnu.tar.gz
    hash=797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4 ;;
  Linux-aarch64|Linux-arm64) asset=aarch64-unknown-linux-gnu.tar.gz
    hash=bcbd317af7c5b6a14c55cbaa601045f4bd2513ec36ae38cc0764bd894e270695 ;;
  Darwin-x86_64) asset=x86_64-apple-darwin.tar.gz
    hash=bc2d0b6e303237480fe03080469f758748775a3f84d84c979e6ecce0517f425e ;;
  Darwin-arm64) asset=aarch64-apple-darwin.tar.gz
    hash=168e74a381e01c4d6d322f04dc72ab08fec416cbfb3aaa7805f209231f61acf6 ;;
  MSYS*-x86_64|MINGW*-x86_64|CYGWIN*-x86_64) asset=x86_64-pc-windows-msvc.zip
    hash=299606d5465efeb44be5601366c4867e668ca0bad96cf3d4e25654f8e271853c ;;
  *) echo "Install elan $version manually on this platform." >&2; exit 1 ;;
esac

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
url="https://github.com/leanprover/elan/releases/download/$version/elan-$asset"
# Keep both attempts in a private directory. Only retry a failed transfer.
fetch() {
  curl -q -fsSL --proto '=https' --connect-timeout 30 --max-time 180 -o "$tmp/archive" "$url"
}
fetch || { sleep 10; fetch; }
(
  cd "$tmp"
  if command -v sha256sum >/dev/null; then
    echo "$hash  archive" | sha256sum -c -
  else
    echo "$hash  archive" | shasum -a 256 -c -
  fi
  if [[ $asset == *.zip ]]; then
    mv archive archive.zip
    if command -v unzip >/dev/null; then
      unzip -q archive.zip elan-init.exe
    else
      powershell -NoProfile -NonInteractive -Command \
        "Expand-Archive -Path archive.zip -DestinationPath . -Force"
    fi
    ./elan-init.exe -y --default-toolchain none
  else
    tar -xzf archive elan-init
    ./elan-init -y --default-toolchain none
  fi
)
