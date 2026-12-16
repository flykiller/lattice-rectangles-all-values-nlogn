import FastCharacters
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Machine.Mixed
noncomputable section
variable {e : ℕ}

def kernel (s : Shape) (back : Bool) (i k : Ix s) :=
  if back then (chi s i k)⁻¹ else chi s i k

def transformAll (s : Shape) (back : Bool) (x : Ix s → ℂ) (k : Ix s) :=
  ∑ i, x i * kernel s back i k

theorem backward (s : Shape) (x : Ix s → ℂ) (k : Ix s) :
    transformAll s true (transformAll s false x) k / s.size = x k := by
  have hn : (s.size:ℂ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt k.isLt).ne'
  simp only [transformAll,kernel,ite_true,Bool.false_eq_true,ite_false,sum_mul]
  rw [sum_comm]
  have aux (i : Ix s) :
      ∑ j, x i * chi s i j * (chi s j k)⁻¹ = x i * (if i = k then (s.size:ℂ) else 0) := by
    rw [← orth s i k,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [chiSwap s j k,div_eq_mul_inv,mul_assoc]
  simp_rw [aux]
  rw [sum_eq_single k]
  · simp [hn]
  · intro j _ hj
    simp [hj]
  · simp

theorem bothTransform (a b : Shape) (back : Bool) (x : Ix (.both a b) → ℂ)
    (k : Ix a) (l : Ix b) :
    transformAll (.both a b) back x (join (k,l)) =
    transformAll a back (fun i => transformAll b back (fun j => x (join (i,j))) l) k := by
  unfold transformAll
  rw [← (join (a:=a) (b:=b)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [kernel,chiJoin]
  cases back <;> simp <;> ring

def vector (r : Radices (U e)) (X : U e → ℂ) (i : Ix r.shape) := X (r.code.symm i)
def spectrum (r : Radices (U e)) (X : U e → ℂ) := transformAll r.shape false (vector r X)

theorem spectrumEq [NeZero e] (r : Radices (U e)) (X : U e → ℂ) (k : Ix r.shape) :
    spectrum r X k = ∑ u, X u * chi r.shape (r.code u) k := by
  unfold spectrum transformAll
  rw [← r.code.sum_comp]
  simp [vector,kernel]

theorem spectrumConv (he : 0 < e) (r : Radices (U e)) (hr : Law r)
    (X Y : U e → ℂ) (k : Ix r.shape) :
    spectrum r (convolve X Y) k = spectrum r X k * spectrum r Y k := by
  let : NeZero e := ⟨he.ne'⟩
  have hun : units e = (univ : Finset (U e)) := by ext; simp [memUnits he]
  rw [spectrumEq,spectrumEq,spectrumEq]
  simp only [convolve,hun,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft u).symm
  intro v
  change X u * Y (u⁻¹ * v) * chi r.shape (r.code v) k =
    X u * chi r.shape (r.code u) k * (Y (u⁻¹*v) * chi r.shape (r.code (u⁻¹*v)) k)
  have hc := hr u (u⁻¹*v) k
  rw [mul_inv_cancel_left] at hc
  rw [hc]
  ring

def pipeline (r : Radices (U e)) (X Y : U e → ℂ) (u : U e) :=
  let z := fun i => spectrum r X i * spectrum r Y i
  transformAll r.shape true z (r.code u) / r.shape.size

theorem pipelineCorrect (he : 0 < e) (X Y : U e → ℂ) (u : U e) :
    pipeline (radix he) X Y u = convolve X Y u := by
  unfold pipeline
  have hh := funext (spectrumConv he (radix he) (radixLaw he) X Y)
  dsimp only
  rw [← hh,spectrum,backward,vector,Equiv.symm_apply_apply]
end
end Rectangles.Analysis.Digits.Fast.Tensor
