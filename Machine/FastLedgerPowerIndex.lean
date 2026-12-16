import FastLedgerPowerRows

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

def position (p q i : ℕ) := Patch.reverse (width p q) (residue p q) (width p q) i

variable {g : Radices (Poles.U k)}

theorem posUnit (ha : Agrees p' k g) (hk : 0 < k) (u : Poles.U k) :
    position p' k (val u) = (g.code u).val := by
  refine Patch.present (by rw [ha.1]; exact (g.code u).isLt) ?_ ?_
  · rw [ha.2,Equiv.symm_apply_apply]
  · intro j hj he
    rw [ha.1] at hj
    let i : Ix g.shape := ⟨j,hj⟩
    have hu := valInj hk ((ha.2 i).symm.trans he)
    have heq := congrArg g.code hu
    rw [Equiv.apply_symm_apply] at heq
    exact congrArg Fin.val heq

theorem posOther (ha : Agrees p' k g) (hi : ¬ i.Coprime k) :
    position p' k i = width p' k := by
  apply Patch.missing
  intro j hj he
  rw [ha.1] at hj
  let t : Ix g.shape := ⟨j,hj⟩
  apply hi
  rw [← he,show residue p' k j = _ from ha.2 t]
  exact valCoprime _

theorem posBound (p q i : ℕ) : position p q i ≤ width p q := Patch.upper le_rfl _ _

theorem access (h : Packed W rowCode (fun x ↦ pair (p x))) (hi : Num W.env n)
    (hl : ∀ x, n x < primary (p x)) :
    Num W.env (fun x ↦ index (p x) (n x)) :=
  Patch.lookup (p:=fun x ↦ primary (p x)) (n:=fun x ↦ sizeAt (p x))
    (a':=fun x ↦ baseAt (p x)) h.split.2 hi hl

theorem posFactor (hi : i < arity k) (j : ℕ) :
    index (after k i) j =
      position ((CRT.bases k)[i]'hi) (CRT.power k ((CRT.bases k)[i]'hi)) j := by
  rw [Factors.factor (k:=k) ⟨i,hi⟩,← powerAt hi]
  rfl

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
