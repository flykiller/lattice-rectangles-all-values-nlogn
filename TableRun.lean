import TableProgram

/-- Print F(1), ..., F(N), one space-separated table per argument.
    Input zero produces an empty line. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Usage: lake env lean --run TableRun.lean N [N ...]")
  for arg in args do
    let some n := arg.toNat? | throw (IO.userError s!"Invalid input {arg}")
    let a := Rectangles.TableProgram.run n
    IO.println (String.intercalate " " (a.toList.map toString))
