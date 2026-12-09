#!/bin/sh
# Discover and check every local module using the configured offline environment.
set -eu
cd "$(dirname -- "$0")"
exec python3 ./build-local.py "$@"
