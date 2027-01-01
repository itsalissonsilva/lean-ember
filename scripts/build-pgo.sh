#!/usr/bin/env bash
# Build the checker into build/mojolean with a profile of its own runs, which saves about 11% of its
# instructions. `mojo build` takes no profile, so LLVM optimizes the IR that it emits.
#   scripts/build-pgo.sh [FILE...]    FILEs are the exports to train on, relative to the repository
# Needs mojo and cc on the PATH, and LLVM 23: opt, llc, llvm-profdata, and clang or rustc for the
# profile runtime.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
# Real declarations: with the small tests of tests/extra, whose rare cases count as much, it saves half.
[[ $# -gt 0 ]] || set -- tests/unit/data/nat-literals-lean-4.37.0.ndjson
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

command -v mojo > /dev/null || { echo "build-pgo: no mojo on the PATH" >&2; exit 1; }
llvm=$(opt --version | grep -oE 'version [0-9]+' | cut -d' ' -f2)
runtime=
if [[ $(clang -dumpversion 2>/dev/null) == "$llvm".* ]]; then
  runtime=$(clang --print-file-name=libclang_rt.profile.a)
fi
if [[ ! -f "$runtime" ]] && rustc -vV 2>/dev/null | grep -q "^LLVM version: $llvm\."; then
  runtime=$(ls "$(rustc --print sysroot)"/lib/rustlib/"$(uname -m)"-*/lib/libprofiler_builtins-*.rlib)
fi
[[ -f "$runtime" ]] || { echo "build-pgo: no profile runtime of LLVM $llvm, from clang or rustc" >&2; exit 1; }
lib=$(dirname "$(python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$(command -v mojo)")")/../lib
lib=$(ls -d "$lib"/python*/site-packages/modular/lib)

mojo build -I src --emit llvm src/main.mojo -o "$work/mojo.ll"
# Mojo's LLVM is newer, and LLVM 23 doesn't know this attribute, a hint.
sed -i 's/ nocreateundeforpoison//g' "$work/mojo.ll"

compile() {  # compile OUT CC-ARGUMENTS -- OPT-ARGUMENTS
  local out=$1 link=()
  shift
  while [[ $1 != -- ]]; do link+=("$1"); shift; done
  shift
  opt -passes='default<O3>' "$@" "$work/mojo.ll" -o "$work/opt.bc"
  llc -O3 -filetype=obj -relocation-model=pic "$work/opt.bc" -o "$work/opt.o"
  cc "$work/opt.o" "${link[@]}" -L"$lib" -lKGENCompilerRTShared -lm -Wl,-rpath,"$lib" -o "$out"
}

# The runtime may be made for a newer glibc than cc's, where `strtol` has another name.
echo 'long strtol(const char *, char **, int);
long __isoc23_strtol(const char *s, char **end, int base) { return strtol(s, end, base); }' > "$work/strtol.c"
compile "$work/train" -Wl,-u,__llvm_profile_runtime "$work/strtol.c" "$runtime" -- -pgo-kind=pgo-instr-gen-pipeline
for file in "$@"; do
  LLVM_PROFILE_FILE="$work/%m.profraw" "$work/train" "$file" > /dev/null
done
llvm-profdata merge -o "$work/profile" "$work"/*.profraw
mkdir -p build
compile build/mojolean -- -pgo-kind=pgo-instr-use-pipeline -profile-file="$work/profile"
echo "built build/mojolean with a profile, $(mojo --version), LLVM $llvm"
