import FastPrepLimits
import SeedCost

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


namespace Machin
variable {b : ℕ}


def values (b k i : ℕ) : Fin 6 → ℤ :=
  let t := Seeds.arc b (2^(2*k)) i
  ![(↑(k-i):ℤ),↑i,↑(2^(2*k):ℕ),↑t.power,t.sign,t.acc]

theorem loopSize (hb : 2 ≤ b) (hu : b ≤ 3) (hi : i ≤ k) (j : Fin 6) :
    Width.Small (4*k+2) (values b k i j) := by
  obtain ⟨hp,_,hs,ha⟩ := Seeds.arcSize hb hu hi
  have hc : k ≤ 2^k := Nat.lt_two_pow_self.le
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 4*k+2 by omega)
  fin_cases j
  · exact TransferWidth.smallNat ((Nat.sub_le _ _).trans (hc.trans ht))
  · exact TransferWidth.smallNat (hi.trans (hc.trans ht))
  · exact TransferWidth.smallNat (Nat.pow_le_pow_right (by decide) (by omega))
  · exact TransferWidth.smallNat hp
  · exact hs.le.trans (one_le_pow₀ (by decide))
  · have hh : (i:ℤ) ≤ 2^k := by exact_mod_cast hi.trans hc
    apply ha.trans
    have hg := mul_le_mul_of_nonneg_right hh (show 0 ≤ (2:ℤ)^(2*k) by positivity)
    rw [← pow_add] at hg
    exact hg.trans (pow_le_pow_right₀ (by decide) (by omega))

theorem start (b : ℕ) (h : Num (env W) n) (hs : Scale.Sized W n) (j : Fin 6) :
    Z (env W) (fun x ↦ values b (n x) 0 j) := by
  fin_cases j
  · exact h.val
  · exact Z.nat 0
  · exact (shift ((Num.const 2).mul h) (scaleMul hs 2)).val
  · exact Z.nat b
  · exact Z.const 1
  · exact Z.const 0

end Machin
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
