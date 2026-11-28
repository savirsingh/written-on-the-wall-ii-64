#!/usr/bin/env sh
set -eu

# Keep only one module's imported environment in memory at a time.
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
for module in Graffiti64 FreshNeighbor OrderReduction TwoLower NoEleven WowWitness MinimumOrder WOWII64; do
    printf 'Checking %s\n' "$module"
    lake env leanchecker --verbose "$module"
done
