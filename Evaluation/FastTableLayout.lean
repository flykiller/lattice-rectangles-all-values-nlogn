import FastTableCore
import FastReaderCore

namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Build

def rows (a b : ℕ) (f : OrderCode → Box.Block) : Box.Rows :=
  Array.ofFn fun i : Fin (b+1) =>
    axisStore (a+1) fun j => Line.both (fun t => f (((i.val:ℤ)+1,j),t))

def bankFrom (N : ℕ) (dirs : ℕ → ℕ → Array VecZ)
    (f : Shape → Key → OrderCode → Box.Block) : Box.Store :=
  Array.ofFn fun i : Fin (dimCount N) =>
    Array.ofFn fun j : Fin (dimCount N) =>
      let a := 2^i.val
      let d := 2^j.val
      if (a+1)*(d+1) ≤ 192*Short.radius N^2 then
        ⟨dirs a d,writeKeys N globalCap fun k =>
          rows a d (f (i.val,j.val) k)⟩
      else ⟨#[],#[]⟩

end Rectangles.Analysis.Digits.Fast.Catalogue
