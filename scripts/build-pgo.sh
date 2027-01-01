#!/usr/bin/env bash
# Build the checker into build/mojolean with a profile of its own runs, which saves about 12% of its
# instructions. `mojo build` takes no profile, so LLVM's `opt` and `llc` optimize the LLVM IR that it emits.
#   scripts/build-pgo.sh [FILE...]    FILEs are the exports to train on, by default tests/extra/good
# Needs mojo, cc, and of one version of LLVM: opt, llc, llvm-profdata and the profile runtime, from
# clang or rustc.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
[[ $# -gt 0 ]] || set -- tests/extra/good/*.ndjson
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

llvm=$(opt --version | grep -oE 'version [0-9]+' | cut -d' ' -f2)
runtime=
if [[ $(clang -dumpversion 2>/dev/null) == "$llvm".* ]]; then
  runtime=$(clang --print-file-name=libclang_rt.profile.a)
elif rustc -vV 2>/dev/null | grep -q "^LLVM version: $llvm\."; then
  runtime=$(ls "$(rustc --print sysroot)"/lib/rustlib/"$(uname -m)"-*/lib/libprofiler_builtins-*.rlib)
fi
[[ -f "$runtime" ]] || { echo "build-pgo: no profile runtime of LLVM $llvm, from clang or rustc" >&2; exit 1; }
lib=$(dirname "$(python3 -c 'import os, sys; print(os.path.realpath(sys.argv[1]))' "$(command -v mojo)")")/../lib
lib=$(ls -d "$lib"/python*/site-packages/modular/lib)

mojo build -I src --emit llvm src/main.mojo -o "$work/mojo.ll"
# Mojo's LLVM is newer: an older one doesn't know this attribute, a hint, and wants a size (-1: unknown)
# in the intrinsics for lifetimes.
sed -i -E 's/ nocreateundeforpoison//g' "$work/mojo.ll"
if [[ $llvm -lt 22 ]]; then
  sed -i -E -e 's/^(declare void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 immarg, ptr/' \
    -e 's/(call void @llvm\.lifetime\.(start|end)\.p0)\(ptr/\1(i64 -1, ptr/g' "$work/mojo.ll"
fi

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
