import FastDirectRead
open Lean Rectangles.Analysis Rectangles.Analysis.Digits.Fast
set_option maxHeartbeats 24000000
set_option maxRecDepth 8192
namespace Rectangles.RegReplay
def extend (root : Name) (pairs : List (Name × Name)) : CoreM Unit := do
  let env ← getEnv
  let mut t : NameMap Name := {}
  for (n,m) in pairs do
    let _ ← getConstInfo n
    let _ ← getConstInfo m
    t := t.insert n m
  let (_,s) := (visit `Resampled env root).run {renames := t}
  unless s.renames.contains root do throwError "Unchanged query"
  for decl in s.pending do
    unless decl.getNames.all (fun n => env.contains n) do
      try addDecl decl
      catch err => throwError "Kernel rejected {decl.getNames}: {err.toMessageData}"
end Rectangles.RegReplay
run_cmd do
  Elab.Command.liftCoreM do
    Rectangles.RegReplay.extend ``Direct.loaded
      [(``Line.Nodal.regularValues,``RegData.values),
       (``Line.Nodal.regularError,``RegData.regularError),
       (``Regular.samples,``RegData.vector),
       (``Regular.samplesEq,``RegData.samplesEq)]
#check Resampled.Rectangles.Analysis.Digits.Fast.Direct.loaded

