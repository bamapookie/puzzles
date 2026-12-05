#!/usr/bin/env bash
# Prints the part of CHANGELOG.md for one version (the lines under its
# "## [1.2.3]" heading, up to the next), and fails if there is none: a
# release has to say what is in it.
#
# usage: tools/changelog.sh 1.2.3
set -euo pipefail
version=$1
notes=$(awk -v v="$version" '
    /^## \[/ { on = (index($0, "## [" v "]") == 1) ; next }
    on { print }' "$(dirname "$0")/../CHANGELOG.md")
if [ -z "$(echo "$notes" | tr -d '[:space:]')" ]; then
    echo "CHANGELOG.md has nothing under a heading for $version" >&2
    exit 1
fi
echo "$notes"
