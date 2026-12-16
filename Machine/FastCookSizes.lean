import FastCookBinary

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Panel Panel.Ladder Line.ZTransform
namespace Power
variable {b h r : ℕ} {u : Digits.Code} {z : ℂ}
variable {f : α → Digits.Code} {B : α → ℕ}

theorem unitSize (hu : Good u z) (hz : ‖z‖ ≤ 1) (hb : b+3 ≤ h) :
    Fixed.fits h (u.eval b) := by
  apply signedCap (B:=b) (c:=1) _ (by omega)
  calc
    _ ≤ ‖unpack b (u.eval b)-z‖+‖z‖ := norm_le_norm_sub_add _ _
    _ ≤ 1+1 := add_le_add ((hu.accurate _).trans (Panel.unitStep _)) hz
    _ = _ := by norm_num

theorem dyad (hb : b ≤ h) : Width.Small h (2^b) := by
  change |(2:ℤ)^b| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by decide) hb

theorem sizes (hu : Good u z) (hz : ‖z‖ ≤ 1) (hi : i ≤ Ladder.bits k)
    (b : ℕ) (j : Fin 9) :
    Width.Small (b+8*Ladder.bits k+6) (state b u k i j) := by
  have hp : Fixed.fits (b+8*Ladder.bits k+6) (u.eval (high b k)) :=
    unitSize hu hz (by unfold high; omega)
  have hc := Ladder.chainGood (Cached.saveGood hu (high b k)) hz (prefixBound hi)
  have ht : Fixed.fits (b+8*Ladder.bits k+6) (digitAt b u k i) :=
    unitSize hc (by rw [norm_pow];exact pow_le_one₀ (norm_nonneg _) hz)
      (by unfold level; omega)
  have hr := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show Ladder.bits k ≤ b+8*Ladder.bits k+6 by omega)
  fin_cases j
  · exact TransferWidth.smallNat ((Nat.sub_le _ _).trans (Nat.lt_two_pow_self.le.trans hr))
  · exact TransferWidth.smallNat ((Ladder.enough k).le.trans hr)
  · exact dyad (show Ladder.bits k-i ≤ _ by omega)
  · exact dyad (show level b k i ≤ _ by unfold level; omega)
  · exact dyad (show 8*i+6 ≤ _ by omega)
  · exact Width.Small.up hp.1.le (Nat.sub_le _ _)
  · exact Width.Small.up hp.2.le (Nat.sub_le _ _)
  · exact Width.Small.up ht.1.le (Nat.sub_le _ _)
  · exact Width.Small.up ht.2.le (Nat.sub_le _ _)

end Power
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
