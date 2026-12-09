#!/bin/sh
# Offline compilation with the locally available Lean and Mathlib caches.
set -eu
project_dir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
lean_bin=${SSE_LEAN_BIN:-/tmp/sse-degree-lean.Qy9SRdrG/lean-4.33.0-darwin_aarch64/bin/lean}
mathlib_project=${SSE_MATHLIB_PROJECT:-/Users/duncanwilson/src/gcp-instance/home/sse_search/formal/lean}
lean_paths="$project_dir"
for package_dir in "$mathlib_project"/.lake/packages/*; do
  build_dir="$package_dir/.lake/build/lib/lean"
  if [ -d "$build_dir" ]; then lean_paths="$lean_paths:$build_dir"; fi
done
export LEAN_PATH="$lean_paths${LEAN_PATH:+:$LEAN_PATH}"
exec "$lean_bin" "$@"
