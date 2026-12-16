import FastTensorProduct
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Machine.Mixed
variable {e : ℕ} {a c : U e → Code} {X Y : U e → ℂ}

def total (a : U e → Code) := ((unitList e).map fun u => (a u).bound).sum

theorem leTotal (he : 0 < e) (a : U e → Code) (u : U e) : (a u).bound ≤ total a := by
  rw [total,← List.sum_toFinset _ (unitNodup _)]
  exact single_le_sum (f:=fun i => (a i).bound) (fun _ _ => Nat.zero_le _)
    (List.mem_toFinset.mpr (unitAll he u))

-- The two arrays of G04 are shared across forward and inverse passes.
def through (r : Radices (U e)) (t : Tables e) (A B b : ℕ) (a c : U e → Code) :
    U e → VecZ :=
  let v := executeAll r.shape A B b (fun i => a (read t i.val)) (fun i => c (read t i.val))
  let out := Array.ofFn v
  fun u => load out (index t u)

theorem throughGood (he : 0 < e) (ha : ∀ u, Good (a u) (X u))
    (hc : ∀ u, Good (c u) (Y u)) (b : ℕ) (u : U e) :
    ‖unpack b (through (radix he) (tables he) (total a) (total c) b a c u) -
      convolve X Y u‖ ≤ stepSize b := by
  let r := radix he
  let t := tables he
  have hh (i : Ix r.shape) : read t i.val = r.code.symm i := readEq r i
  have hf : ∀ i : Ix r.shape, Good (a (read t i.val)) (vector r X i) :=
    fun i => by rw [hh]; exact ha _
  have hg : ∀ i : Ix r.shape, Good (c (read t i.val)) (vector r Y i) :=
    fun i => by rw [hh]; exact hc _
  rw [← pipelineCorrect he]
  unfold through
  rw [tables,indexEq he,loadFn _ (r.code u).isLt]
  exact executeAllGood b hf hg (fun i => leTotal he _ _) (fun i => leTotal he _ _) (r.code u)

def cache (he : 0 < e) (a c : U e → Code) (H : ℕ) : U e → Code :=
  let r := radix he
  let t := Machine.Mixed.build r
  let A := total a
  let B := total c
  let v := through r t A B H a c
  fun u => Cached.stored ⟨e * (A*B),fun b => through r t A B b a c u⟩ H (v u)

theorem cacheGood (he : 0 < e) (ha : ∀ u, Good (a u) (X u))
    (hc : ∀ u, Good (c u) (Y u)) (H : ℕ) (u : U e) :
    Good (cache he a c H u) (convolve X Y u) := by
  let : NeZero e := ⟨he.ne'⟩
  apply Cached.storedGood _ _ _ (throughGood he ha hc H u)
  refine ⟨?_,fun b => throughGood he ha hc b u⟩
  change ‖convolve X Y u‖ ≤ ((e * (total a*total c) : ℕ):ℝ)
  rw [convolve,Nat.cast_mul,Nat.cast_mul]
  have hcard : (units e).card ≤ e := by
    rw [units,dite_eq_left he,card_univ,ZMod.card_units_eq_totient]
    exact Nat.totient_le _
  refine (norm_sum_le _ _).trans (le_trans (b := ∑ _ ∈ units e, (total a:ℝ)*total c) ?_ ?_)
  · apply sum_le_sum
    intro i _
    rw [norm_mul]
    exact mul_le_mul ((ha i).bounded.trans (Nat.cast_le.mpr (leTotal he _ _)))
      ((hc _).bounded.trans (Nat.cast_le.mpr (leTotal he _ _))) (norm_nonneg _) (by positivity)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)

end Rectangles.Analysis.Digits.Fast.Tensor
