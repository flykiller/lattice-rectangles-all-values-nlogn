import FastPrimePlan
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

-- main.tex, res:transform. The binary tree keeps the grouping of the
-- consecutive mixed-radix digits. A singleton has no arithmetic passes.
inductive Shape where
  | one
  | axis (n : ℕ)
  | both (a b : Shape)

def Shape.size : Shape → ℕ
  | .one => 1
  | .axis n => n
  | .both a b => a.size * b.size

def Shape.dims : Shape → List ℕ
  | .one => []
  | .axis n => [n]
  | .both a b => a.dims ++ b.dims

theorem dimension (s : Shape) : s.dims.prod = s.size := by
  induction s with
  | one => rfl
  | axis n => simp [Shape.dims,Shape.size]
  | both a b ha hb => simp only [Shape.dims,Shape.size,List.prod_append,ha,hb]

abbrev Ix (s : Shape) := Fin s.size
def join {a b : Shape} : Ix a × Ix b ≃ Ix (.both a b) := finProdFinEquiv

noncomputable section
def wave (n : ℕ) := root (2*n) ^ 2
theorem primitive {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (wave n) n :=
  IsPrimitiveRoot.pow (by omega : 0 < 2*n) (primitiveRoot (by omega)) rfl

def chi : (s : Shape) → Ix s → Ix s → ℂ
  | .one,_,_ => 1
  | .axis n,i,k => ((wave n)^k.val)^i.val
  | .both a b,i,k =>
    let e := join (a:=a) (b:=b)
    chi a (e.symm i).1 (e.symm k).1 * chi b (e.symm i).2 (e.symm k).2

theorem chiJoin {a b : Shape} (i k : Ix a × Ix b) :
    chi (.both a b) (join i) (join k) = chi a i.1 k.1 * chi b i.2 k.2 := by
  simp only [chi,Equiv.symm_apply_apply]

theorem chiSwap (s : Shape) (i k : Ix s) : chi s i k = chi s k i := by
  induction s with
  | one => rfl
  | axis n => simp only [chi,← pow_mul,mul_comm]
  | both a b ha hb =>
    obtain ⟨i,rfl⟩ := (join (a:=a) (b:=b)).surjective i
    obtain ⟨k,rfl⟩ := (join (a:=a) (b:=b)).surjective k
    rw [chiJoin,chiJoin,ha,hb]

theorem chiNorm (s : Shape) (i k : Ix s) : ‖chi s i k‖ = 1 := by
  induction s with
  | one => simp [chi]
  | axis n =>
    have hn : 0 < n := Nat.zero_lt_of_lt (show i.val < n from i.isLt)
    rw [chi,norm_pow,norm_pow,(primitive hn).norm'_eq_one hn.ne',one_pow,one_pow]
  | both a b ha hb =>
    simp only [chi,norm_mul,ha,hb,mul_one]

theorem orth (s : Shape) (i j : Ix s) :
    ∑ k, chi s i k / chi s j k = if i = j then (s.size : ℂ) else 0 := by
  induction s with
  | one =>
    have h : i = j := Subsingleton.elim (α:=Fin 1) i j
    rw [ite_eq_left h]
    simp only [chi,div_self one_ne_zero,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one]
  | axis n =>
    have hi : i.val < n := i.isLt
    have hj : j.val < n := j.isLt
    have h := orthogonal (primitive (Nat.zero_lt_of_lt hj)) hj i.val
    rw [Nat.mod_eq_of_lt hi,← Fin.sum_univ_eq_sum_range] at h
    convert h using 1
    · apply sum_congr rfl
      intro k _
      rw [chiSwap _ i,chiSwap _ j,chi,chi,div_pow]
    · by_cases e : i = j
      · subst j
        rw [ite_eq_left rfl,ite_eq_left rfl]; rfl
      · have hv : i.val ≠ j.val := fun h ↦ e (Fin.ext h)
        rw [ite_eq_right e,ite_eq_right hv]
  | both a b ha hb =>
    let e := join (a:=a) (b:=b)
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [e,chiJoin,mul_div_mul_comm,← mul_sum,← sum_mul,ha,hb,
      Equiv.apply_eq_iff_eq,Shape.size,Nat.cast_mul]
    by_cases h : i = j
    · subst j; simp
    · rcases i with ⟨x,y⟩
      rcases j with ⟨z,t⟩
      by_cases hx : x = z
      · have hy : y ≠ t := by rintro rfl; exact h (by rw [hx])
        simp [hx,hy]
      · simp [hx,h]

end
end Rectangles.Analysis.Digits.Fast.Tensor
