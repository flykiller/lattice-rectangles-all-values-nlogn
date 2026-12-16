import FastPrepRowsReady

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

namespace Scale
variable {W : World α}


theorem clogFormula {x : ℕ} (h : 1 < x) : Nat.clog 2 x = Nat.log 2 (x-1)+1 := by
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (x-1)
    omega
  · apply Nat.succ_le_of_lt
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    exact (Nat.pow_log_le_self _ (by omega : x-1 ≠ 0)).trans_lt (by omega)

theorem ceilLog (hn : Num W.env n) : Num W.env (fun x ↦ Nat.clog 2 (n x)) := by
  apply World.branchNum (b := fun x ↦ n x < 2) (World.Codec.testLt hn (Num.const 2))
  · exact (Num.const 0).eq (fun x ↦ (Nat.clog_of_right_le_one
      (show n x.val ≤ 1 from Nat.le_of_lt_succ x.property) 2).symm)
  · let q : Subtype (fun x ↦ ¬n x < 2) → α := Subtype.val
    have h : ∀ x, 1 < n (q x) := fun x ↦ Nat.le_of_not_lt x.property
    have g := (World.pullNum hn q).sub (Num.const 1)
    have l := World.readLog g (fun x ↦ Nat.sub_pos_of_lt (h x))
    exact (l.add (Num.const 1)).eq (fun x ↦ (clogFormula (h x)).symm)

theorem costOfLog (hn : Num W.env n) :
    ∃ D, ∀ x, 2^32 ≤ W.N x → Nat.clog 2 (n x) ≤ D*precision (W.N x) := by
  obtain ⟨D,d⟩ := (World.realize hn.val).narrow
  refine ⟨D,?_⟩
  intro x hx
  have hh : |(n x:ℤ)| ≤ 2^(D*precision (W.N x)) := d x hx
  rw [abs_of_nonneg (by positivity)] at hh
  exact Nat.clog_le_of_le_pow (by exact_mod_cast hh)

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
