import FastExactFFT
import WideGroupStorage
import FastSeedBound

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount Spread.TwoPass
attribute [local irreducible] input
theorem scalarSum {S : Finset ℕ} {f : ℕ → ℤ} (hc : S.card ≤ 2^k)
    (h : ∀ i ∈ S, CyclicRow.Width.Small d (f i)) :
    CyclicRow.Width.Small (k+d) (∑ i ∈ S, f i) := by
  apply (abs_sum_le_sum_abs f S).trans
  apply (sum_le_card_nsmul S _ ((2:ℤ)^d) h).trans
  rw [nsmul_eq_mul,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem vecSum {S : Finset ℕ} {f : ℕ → VecZ} (hc : S.card ≤ 2^k)
    (h : ∀ i ∈ S, Bounded d (f i)) : Bounded (k+d) (∑ i ∈ S, f i) := by
  unfold Bounded
  rw [Prod.fst_sum,Prod.snd_sum]
  exact ⟨scalarSum hc (fun i hi => (h i hi).1),scalarSum hc (fun i hi => (h i hi).2)⟩

theorem groupCell (hi : i < 2*N.sqrt) :
    Bounded (19*precision N+202) (load (columns N).poles.groups i) := by
  let a := fastScan N (weightData N)
  have he : load (columns N).poles.groups i =
      ZTransform.shrink (2^groupGuard N) (load a.data i) := by
    change load (fastGroups N (weightData N)).data i = _
    simp only [fastGroups,loadFn _ hi]
    rfl
  rw [he]
  exact shrinkWithin (fromFits (fastAccumulatorFits _ hi) le_rfl) (by positivity)

def scan (N : ℕ) (k : ℕ) :=
  MainFFT.divideScan N k (columns N).poles.groups

theorem scanWidth (hi : 0 < i) (hu : i ≤ N) (hk : k < 2*N.sqrt) :
    Bounded (20*precision N+203) (load (scan N k).data i) := by
  rw [scan,(MainFFT.divideSpec _ _ _).2.2 i hi hu]
  have hc : (Ico 1 (k+1)).card ≤ 2^(precision N+1) := by
    rw [Nat.card_Ico,pow_succ]
    have := Nat.sqrt_le_self N
    have := Signal.powerSize N
    omega
  rw [show 20*precision N+203 = precision N+1+(19*precision N+202) by omega]
  apply vecSum hc
  intro j hj
  have hh := mem_Ico.mp hj
  split
  · exact groupCell (by omega)
  · exact ⟨scalarZero _,scalarZero _⟩

end Rectangles.Analysis.Digits.Fast.Exact
