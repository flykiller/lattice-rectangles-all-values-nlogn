# Counting all lattice rectangles in O(N log N) word operations

For each `n`, let `F(n)` count the nondegenerate rectangles with vertices in
`{0, …, n−1}²`, including tilted rectangles and squares. The program returns
`F(1), …, F(N)` in order.

## Build and run

Use [elan](https://github.com/leanprover/elan) with the pinned Lean and Mathlib
versions (4.36.0). Run these commands from the directory containing `lakefile.toml`.
The first build can take several hours.

```sh
lake exe cache get
lake build
lake env lean --run TableRun.lean 8
```

```text
0 1 10 44 130 313 640 1192
```

[TableRun.lean](TableRun.lean) prints one line per input. Input `0` produces an
empty line. [TableProgram.lean](TableProgram.lean) uses an exact finite formula
for `N < 2^32` and the fast algorithm for larger inputs.

The default build includes the proofs cited in the paper. The six files in
[tests](tests) prove additional statements from the appendices. For just the
main theorem and the executable, use `lake build RectanglesMain`.

## Check the proof

[PaperTarget.lean](PaperTarget.lean) defines the machine and the statement
`Rectangles.Paper.Main`. [PaperSolution.lean](PaperSolution.lean) proves it.
[TableMachine.lean](TableMachine.lean) proves that the machine produces the same
table as the executable Lean function on every input.

The machine uses O(N log N) word operations and O(N) words of O(log N) bits.
The same execution costs O(N log² N) bit operations and O(N log N) bits of memory.

```sh
lake env lean --stdin <<'LEAN'
import TableMachine
example : Rectangles.Paper.Main := Rectangles.Paper.provedMain
example : ∃ p, Rectangles.TableProgram.Implements p := Rectangles.TableProgram.certified
#print axioms Rectangles.Paper.provedMain
#print axioms Rectangles.TableProgram.certified
LEAN
```

Both proofs use only `propext`, `Classical.choice` and `Quot.sound`.
