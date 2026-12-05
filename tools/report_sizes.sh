#!/usr/bin/env bash
# Writes the sizes of the built packages, and of the native libraries in
# the release APK for each kind of processor, as Markdown.
#
# usage: tools/report_sizes.sh app/build/outputs
set -euo pipefail
out=$1
kb() { echo "$(( ($1 + 512) / 1024 )) KB"; }
echo "### Package sizes"
echo
echo "| File | Size |"
echo "| --- | --- |"
for f in "$out"/apk/debug/*.apk "$out"/apk/release/*.apk "$out"/bundle/release/*.aab; do
    [ -e "$f" ] || continue
    echo "| ${f#"$out"/} | $(kb "$(stat -c %s "$f")") |"
done
apk=$(ls "$out"/apk/release/*.apk 2>/dev/null | head -n 1 || true)
if [ -n "$apk" ]; then
    echo
    echo "### Inside the release APK"
    echo
    echo "| Part | Size (uncompressed) |"
    echo "| --- | --- |"
    unzip -l "$apk" | awk '
        $4 ~ /^lib\/[^\/]+\/./ { split($4, p, "/"); part = "lib/" p[2] }
        $4 ~ /^classes.*\.dex$/ { part = "dex" }
        $4 ~ /^assets\// { part = "assets" }
        $4 ~ /^res\// || $4 == "resources.arsc" { part = "resources" }
        part != "" { size[part] += $1; part = "" }
        END { for (k in size) printf "| %s | %d KB |\n", k, (size[k] + 512) / 1024 }' | sort
fi
