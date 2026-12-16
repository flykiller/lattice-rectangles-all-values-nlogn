import FastCookMatrix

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
namespace Cook
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
open Safe WindowDigits
namespace Weights
variable {b : ℕ → ℕ} {B I J : α → ℕ} {H : ℕ}

theorem scaleLinear (h : BSize.Linear b) : BSize.Linear (scaleAt b) :=
  (h.add BSize.Linear.bit).add (BSize.Linear.fixed 6)

theorem trigSize (hn : 2 ≤ N) (H : ℕ) :
    (WindowDigits.sine N H).natAbs ≤ 2^H+1 := by
  obtain ⟨hl,hu⟩ := WindowDigits.sineBound hn H
  have ht := (WindowDigits.tauRange hn).2
  have hb : (WindowDigits.sine N H:ℝ) ≤ 2^H+1 := by
    have := (abs_le.mp hu).2
    linarith only [this,mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (2:ℝ)^H)]
  have he : WindowDigits.sine N H ≤ (2:ℤ)^H+1 := by exact_mod_cast hb
  have h : ((WindowDigits.sine N H).natAbs:ℤ) ≤ 2^H+1 := by
    rwa [Int.natCast_natAbs,abs_of_nonneg hl]
  exact_mod_cast h

theorem trigBound (h : BSize.Linear b) : Tapes.Bound (trig b) := by
  apply Tapes.Bound.ofFamily (k := 1) FixedWidth.signed.measured
  · exact ⟨_,(scaleLinear h).power.add (LogWidth.fixed 1),fun _ hn ↦
      Enclosed.single (trigSize (by omega) _) (Nat.succ_pos _)⟩
  · intro N hn
    change 1 ≤ _
    omega

theorem inRange (hn : 2 ≤ N) (hk : k < N.sqrt) (H m : ℕ) (i j : Fin 2) :
    WindowDigits.get (WindowDigits.power N.sqrt (2^H) (WindowDigits.sine N H) m) i j k ∈
      Set.Icc (0:ℤ) (2^H) := by
  obtain ⟨hl,hu⟩ := WindowDigits.sineBound hn H
  have hh : |(WindowDigits.sine N H:ℝ) - ↑((2:ℤ)^H)*WindowDigits.tau N| ≤ 1 := by
    push_cast;exact hu
  exact (powerGood (by positivity) hl (tauRange hn).1 hh m i j hk).1

def cellWords (h : ℕ) := 2^h+2+(2^h+2)+1
theorem cellBound (hn : 2 ≤ N) (hk : k < N.sqrt) (H m : ℕ) :
    Enclosed (cellWords H) (cells.pack (cell N H m k)) := by
  let A := WindowDigits.power N.sqrt (2^H) (WindowDigits.sine N H) m
  have hb (i j : Fin 2) : Width.Small H (WindowDigits.get A i j k) := by
    obtain ⟨hl,hu⟩ := inRange hn hk H m i j
    change |WindowDigits.get A i j k| ≤ _
    rw [abs_of_nonneg hl]
    exact hu
  have hv (i : Fin 2) : Bounded H (WindowDigits.get A i 0 k, WindowDigits.get A i 1 k) :=
    ⟨hb i 0,hb i 1⟩
  exact Enclosed.joined (BSize.vecWord (hv 0)) (BSize.vecWord (hv 1))

end Weights
end Cook
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
