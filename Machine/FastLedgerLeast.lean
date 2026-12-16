import FastLedgerUniform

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

namespace Factors

def least (n : ℕ) := max 2 n.minFac
def steps (n : ℕ) := least n - 2

theorem stop (n : ℕ) : steps n+2 = least n := Nat.sub_add_cancel (le_max_left ..)

theorem le (n : ℕ) : least n ≤ n+2 := by
  by_cases hn : n=0
  · rw [hn,least,Nat.minFac_zero];decide
  have := Nat.minFac_le (show 0<n by omega)
  unfold least
  omega

theorem continue_iff (hi : i ≤ steps k) :
    i < steps k ↔ i+2 < k ∧ 0 < k%(i+2) := by
  have he := stop k
  constructor
  · intro hl
    have hu : i+2 < k.minFac := by unfold least at he;omega
    have hk : 0 < k := by
      by_contra! h
      rw [show k=0 by omega,Nat.minFac_zero] at hu;omega
    refine ⟨hu.trans_le (Nat.minFac_le hk),?_⟩
    by_contra! h
    exact (Nat.not_le_of_lt hu) (Nat.minFac_le_of_dvd (by omega)
      (Nat.dvd_of_mod_eq_zero (by omega)))
  · intro h
    by_contra! ha
    have hm := Nat.minFac_dvd k
    have hp : k.minFac = i+2 := by
      have := (Nat.minFac_prime (show k ≠ 1 by omega)).two_le
      unfold least at he
      omega
    rw [hp] at hm
    exact (Nat.ne_of_gt h.2) (Nat.mod_eq_zero_of_dvd hm)

theorem loop (hn : Num W.env n) :
    OneLoop.Machine W (fun x ↦ steps (n x)) (fun _ i ↦ ((i+2:ℕ):ℤ)) := by
  refine ⟨Z.const 2,?_,?_,?_⟩
  · obtain ⟨d,hd⟩ := (World.realize (hn.add (Num.const 2)).val).narrow
    refine ⟨d,fun x hx i hi ↦ smallNatLe (hd x hx) ?_⟩
    exact (Nat.add_le_add_right hi 2).trans ((stop _).trans_le (le _))
  · intro β U q i v hl hv
    have hs : Num U.env (fun y ↦ i y+2) := hv
    have hu := v.number hn
    have ht := Codec.testLt hs hu
    have hg := Codec.testLt (Num.const 0) (hu.mod hs)
    refine (ht.mul hg).eq ?_
    intro y
    have h := continue_iff (hl y)
    split_ifs <;> first | rfl | tauto
  · intro β U q i v hl hv
    exact (hv.add (Z.const 1)).eq (by intro y;push_cast;ring)

end Factors
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
