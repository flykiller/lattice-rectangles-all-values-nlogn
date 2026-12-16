import FastScriptExtra
import FastRamSquare

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells
open Line
variable {ι : Type} {v : ι → ℤ} {addr : ι → ℕ} {D : ℕ}

theorem Batch.place (fs : List (Formula ι)) (g : Size N w a c) (h : Ready m N s M)
    (hi : Inputs addr v k M) (hv : valid v fs)
    (hb : ∀ i, Width.Small (D*precision N) (v i))
    (hk : 9 ≤ k) (hm : k+depth fs ≤ N) (hc : scale D fs + 3 ≤ c) :
    (fragment addr k fs).Works a c m N s M
      (fun T ↦ results T k (fs.map (Formula.eval v)) ∧ Stable M T k (depth fs)) := by
  exact run fs g h hi hv hb hk hm hc

def moveWord (i j : ℕ) := script [.binary i i j (.op .bor)]

theorem moveWordSpec (g : Size N w a c) (h : Ready m N s M) (hi : i < N) (hj : j < N) :
    (moveWord i j).Works a c m N s M
      (fun T ↦ T j = M i ∧ ∀ k, k ≠ j → T k = M k) := by
  apply (scriptWorks g h (us := [.binary i i j (.op .bor)]) (by
    simp only [Assignment.slots,Assignment.limit]; omega)).weaken
  rintro T rfl
  change Function.update M j (alu .bor (M i) (M i)) j = M i ∧
    ∀ k, k ≠ j → Function.update M j (alu .bor (M i) (M i)) k = M k
  rw [copyEq]
  exact ⟨Function.update_self ..,fun _ e ↦ Function.update_of_ne e _ _⟩

theorem extraBound (hx : Width.Small i (j:ℤ)) : extra j ≤ i+3 := by
  have ht : j ≤ 2^i := by
    have hh : |(j:ℤ)| ≤ 2^i := hx
    rw [abs_of_nonneg (by positivity)] at hh
    exact_mod_cast hh
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  have hp : 0 < (2:ℕ)^i := by positivity
  omega

theorem formulaRoom (g : Size N w a c) (f : Formula ι) (hv : f.valid v)
    (hb : ∀ i, Width.Small (D*precision N) (v i)) (he : f.eval v = (j:ℤ))
    (hc : f.scale D + 3 ≤ c) : extra j < w := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hz := f.small hb hp hv
  rw [he] at hz
  have hr := Nat.mul_le_mul_right (precision N) hc
  rw [Nat.add_mul] at hr
  have ht := g.room (show f.scale D * precision N + 1 < c*precision N by omega)
  have hu := extraBound hz
  omega

end Cells

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
