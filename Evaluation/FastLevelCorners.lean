import FastBlockCore
import FastLevelEndpoint
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

theorem cornersEq (c : ChartZ) (h : Nodal.Address) (u : Box.Block) :
    (corners c h u).data = Box.residual c h u ∧ (corners c h u).reads ≤ 5 := by
  simp only [corners,cornerAt,Series.get,Box.residual,Nodal.window]
  by_cases e : u.ranks.getD h.stop 0 ≤ u.ranks.getD h.first 0
  · simp [Array.getD_eq_getD_getElem?] at e ⊢
    simp [e]
  · by_cases q : u.ranks.getD h.stop 0 = u.ranks.getD h.first 0 + 1
    · simp only [Array.getD_eq_getD_getElem?] at e q ⊢
      simp [q]
    · simp only [Array.getD_eq_getD_getElem?] at e q ⊢
      simp [e,q]

theorem readEndsEq (h : Nodal.Address) (u : Box.Block) (i b : ℕ) :
    unpack b (readEnds h u i).data =
      Nodal.cachedInterval h ((Box.restore b u).sums.getD i #[]) := by
  rw [← Box.readEq]
  simp only [readEnds,Series.get,Box.read,unpack,Int.cast_sub]
  apply Complex.ext <;> simp only [Complex.sub_re,Complex.sub_im] <;> ring

theorem tabulateBound {α : Type} (f : ℕ → Counted α) (n B : ℕ)
    (hf : ∀ i < n, (f i).reads ≤ B) : (tabulate f n).reads ≤ n*B := by
  induction n with
  | zero => simp [tabulate]
  | succ n ih =>
    rw [tabulate,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => hf i (by omega))) (hf n (by omega))

end Rectangles.Analysis.Digits.Fast.Level
