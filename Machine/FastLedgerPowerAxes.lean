import FastLedgerTwoPowers

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

def Agrees (p q : ℕ) (g : Radices (Poles.U q)) : Prop :=
  width p q = g.shape.size ∧ ∀ i : Ix g.shape, residue p q i.val = val (g.code.symm i)

theorem agree (hp : p'.Prime) (k : ℕ) :
    Agrees p' (p'^(k+1)) (primeAxes hp k) := by
  refine ⟨(widthEq hp k).trans (sizeEq (pow_pos hp.pos _) _).symm,?_⟩
  by_cases h : p' = 2
  · subst p'
    rw [primeAxes,dite_eq_left rfl]
    intro i
    exact binaryEq k i
  exact oddEq hp h k

theorem agreeCast (hp : p'.Prime) (he : k+1=l) :
    Agrees p' (p'^l) (Eq.mp (congrArg (fun n ↦ Radices (Poles.U (p'^n))) he)
      (primeAxes hp k)) := by
  subst l
  exact agree hp k

theorem agreeFactor (h : p' ∈ CRT.bases k) :
    Agrees p' (CRT.power k p') (Mixed.factor k p' h) :=
  agreeCast (CRT.primePower h).1 (Nat.sub_add_cancel (CRT.primePower h).2.1)

theorem right (h : p' ∈ CRT.bases k) (u : Poles.U (CRT.power k p')) :
    residue p' (CRT.power k p') ((Mixed.factor k p' h).code u).val = val u := by
  rw [(agreeFactor h).2,Equiv.symm_apply_apply]

theorem localBound (p q i : ℕ) (hq : 0 < q) : residue p q i < q := by
  unfold residue binaryAt
  split <;> exact Nat.mod_lt _ hq

theorem short (p q : ℕ) : width p q ≤ q := Nat.sub_le .. 

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
