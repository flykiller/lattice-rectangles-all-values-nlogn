import FastPrepPointDigits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Points
variable {d : α → ℕ}
open Seeds (steps)

def magnitudes (N : ℕ) := (Radial.points N).magnitudes
def rotations (N : ℕ) := (Radial.points N).rotations

theorem magSize (N : ℕ) : (magnitudes N).size = N.sqrt+1 := by
  simp only [magnitudes,Radial.points,Radial.build,Single.makeColumn,Array.size_ofFn]

theorem rotSize (N : ℕ) : (rotations N).size = Level.denominator N := by
  simp only [rotations,Radial.points,Radial.build,RootBank.table,Array.size_ofFn]

theorem magnitude (hn : Num W.env W.N) (hr : Num W.env (fun x ↦ (W.N x).sqrt))
    (hl : ∀ x, 2^32 ≤ W.N x) (hi : Num W.env p)
    (ht : ∀ x, p x < (magnitudes (W.N x)).size) :
    V (env W) (fun x ↦ (magnitudes (W.N x)).getD (p x) 0) := by
  have ha : Num W.env (fun x ↦ Radial.index (W.N x) (p x)) :=
    (((Num.const 2).mul (Scale.precisionAt hn)).add (Num.const 69)).mul hi
  have hd : Num W.env (fun x ↦ Radial.den (W.N x)) := (Num.const 9).mul (Scale.denominator hn)
  have he (x : α) : p x < (W.N x).sqrt+1 := by simpa only [magSize] using ht x
  apply (radial (unit hn hr) (number ha) (number hd)
    (fun x ↦ Radial.indexLt (hl x) (Nat.le_of_lt_succ (he x)))).eq
  intro x
  change _ = (Single.makeColumn ((W.N x).sqrt+1)
    (RootBank.prec (W.N x)) (Radial.direct (W.N x))).getD (p x) 0
  rw [Single.columnEq _ _ _ (he x)]
  rfl

end Points
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
