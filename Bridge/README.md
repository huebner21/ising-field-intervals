# Optional check of the multigrid connection

[Bridge.lean](Bridge.lean) checks the cancelled transformation, degree, equivalence of inequalities, identification of the optimizer and uniqueness in the odd-length construction in Section 3.3. It imports the field project and the [pinned Lottes companion](https://github.com/huebner21/lottes-optimal-polynomial/tree/c585271b101a18014f8c077efe5068a20796b476). The papers and their standalone Lean projects can be read and built independently.

With both Lean projects built using their respective READMEs, run these commands from the interval repository root on macOS or Linux. Set other to the absolute path of the companion checkout at the cited commit.

~~~sh
set -eu
other=/path/to/lottes-optimal-polynomial
cmp Lean/Alternation.lean "$other/Lean/Alternation.lean"
here="$PWD"
dest=$(mktemp -d)
cd Lean
lake env sh -ec '
export LEAN_PATH="$1/.lake/build/lib/lean:$2/Lean/.lake/build/lib/lean:$LEAN_PATH"
cd "$3/Bridge"
lean -o "$4/Bridge.olean" Bridge.lean
LEAN_PATH="$4:$LEAN_PATH" lean BridgeAxioms.lean
' sh "$PWD" "$other" "$here" "$dest"
~~~

The [axiom log](../Checks/Bridge.log) is separate from the field kernel replay. The project imports use the same source for Alternation.
