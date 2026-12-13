#!/usr/bin/env bash
# Copyright 2026 Jeremy Lawrence. Licensed under Apache-2.0.
# One clean, sequential proof build and (by default) a separate kernel replay.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
sha256sum --quiet -c MANIFEST.sha256
fc=${FC:?Set FC to the pinned, built formal-conjectures directory}
fc=$(cd "$fc" && pwd)
out=${1:?Pass an absolute path to a new output directory}
[[ "$out" = /* && ! -e "$out" ]] || { echo "Use a new absolute output path."; exit 2; }
(cd "$fc" && sha256sum --quiet -c "$here/inputs.sha256")
export ELAN_TOOLCHAIN="$(cat lean-toolchain)"
export LEAN_NUM_THREADS=1
unset LEAN_PATH LEAN_SRC_PATH
base=$(cd "$fc" && lake env printenv LEAN_PATH)
mkdir "$out"
mkdir "$out/lib"
lean --version | tee "$out/version.txt"
grep -Fq '4.33.1' "$out/version.txt"
grep -Fq '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' "$out/version.txt"
cd "$out"
export LEAN_PATH="$out/lib:$base"
date -u +%FT%TZ > start
while read -r name; do
  [[ "$name" =~ ^[A-Za-z0-9]+$ ]]
  cp "$here/lean/$name.lean" .
  echo "$(date -u +%FT%TZ) $name"
  { time lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false -o "lib/$name.olean" "$name.lean"; } > "$name.log" 2>&1 || { tail -c 2400 "$name.log"; exit 1; }
  sha256sum "$name.lean" "lib/$name.olean" >> objects.sha256
done < "$here/order.txt"
date -u +%FT%TZ > compiled
sha256sum --quiet -c objects.sha256
python3 -B "$here/audit/logs.py" "$here" "$out"
if [[ "${REPLAY:-1}" == 1 ]]; then
  export LEAN_PATH="$base"
  # No locally built proofs on the import path. Read them as data only.
  cd "$here"
  { time lean -j1 --run audit/KernelClosure.lean "$out/lib" audit/pool.txt audit/base.txt; } > "$out/kernel.log" 2>&1 || { tail -c 2400 "$out/kernel.log"; exit 1; }
  grep -Fxq 'incompatible declaration rejected' "$out/kernel.log"
  grep -Fxq 'confirmed SixRoots.universal_six against SpecClosure.universal' "$out/kernel.log"
  tail -10 "$out/kernel.log"
  (cd "$out" && sha256sum --quiet -c objects.sha256)
fi
cd "$here"
sha256sum --quiet -c MANIFEST.sha256
date -u +%FT%TZ > "$out/finished"
echo "SixRoots.universal_six verified."
