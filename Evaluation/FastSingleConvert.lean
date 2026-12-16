import FastSingleCore
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Level
def convert (N s k c : ℕ) (w p : Bool) (T : Bank) : Interp.Output → Output
  | none => none
  | some (r,x,y,z,t) =>
    let f := finish N s k c w p T
    some (r,f x,f y,f z,f t)

def applyBoth (N s k c : ℕ) (w p : Bool) (T : Bank) (v : Interp.Output × Interp.Output) :=
  let f := convert N s k c w p T
  (f v.1,f v.2)

end Rectangles.Analysis.Digits.Fast.Single
