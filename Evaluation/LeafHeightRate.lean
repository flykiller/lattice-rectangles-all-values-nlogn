import LeafHeightSize
namespace Rectangles.LeafHeight
noncomputable section
open Finset
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {M : Submonoid ℂ} {S T : Set ℂ} {x y z : ℂ} {n k c d : ℕ}

theorem Rate.mono (h : Rate M c x) (hc : c ≤ d) : Rate M d x := by
  obtain ⟨S,b,hs,hb⟩ := h
  exact ⟨S,b,hs,fun i => (hb i).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))⟩

theorem Rate.one : Rate M 1 1 := by
  refine ⟨{1},1,Set.finite_singleton _,fun i => ?_⟩
  rw [one_pow,one_mul,one_pow]
  exact .gen rfl

theorem Rate.mul (h : Rate M c x) (g : Rate M d y) : Rate M (c*d) (x*y) := by
  obtain ⟨S,b,hs,hb⟩ := h
  obtain ⟨T,a,ht,ha⟩ := g
  refine ⟨mix S T,b*a,hs.image2 _ ht,fun i => ?_⟩
  rw [mul_pow,mul_pow,show b*a*(c^i*d^i) = b*c^i*(a*d^i) by ring]
  exact (hb i).prod (ha i)

theorem Rate.add (h : Rate M c x) (g : Rate M d y) : Rate M (c+d) (x+y) := by
  obtain ⟨S,b,hs,hb⟩ := h
  obtain ⟨T,a,ht,ha⟩ := g
  refine ⟨mix S T,b*a,hs.image2 _ ht,fun i => ?_⟩
  rw [add_pow,add_pow,Finset.mul_sum]
  apply Len.sum
  intro j _
  simp only [Nat.cast_id]
  rw [show b*a*(c^j*d^(i-j)*i.choose j) = (b*c^j*(a*d^(i-j)))*i.choose j by ring]
  exact ((hb j).prod (ha (i-j))).times _

theorem Rate.neg (h : Rate M c x) : Rate M c (-x) := by
  obtain ⟨S,b,hs,hb⟩ := h
  refine ⟨S,b,hs,fun i => ?_⟩
  rcases Nat.even_or_odd i with hi|hi
  · rw [hi.neg_pow]; exact hb i
  · rw [hi.neg_pow]; exact (hb i).neg

theorem Rate.root (h : Rate M c x) (hc : 1 ≤ c) (hd : 0 < d) (hk : k ≤ d)
    (hy : y^d = x^k) : Rate M c y := by
  obtain ⟨S,b,hs,hb⟩ := h
  let T := (fun j : ℕ => y^j) '' (↑(range d) : Set ℕ)
  have ht : T.Finite := (range d).finite_toSet.image _
  refine ⟨mix S T,b,hs.image2 _ ht,fun i => ?_⟩
  have hr : Len M T 1 (y^(i%d)) :=
    .gen ⟨i%d,mem_range.mpr (Nat.mod_lt i hd),rfl⟩
  have he : y^i = x^(k*(i/d))*y^(i%d) := by
    conv => lhs; rw [← Nat.div_add_mod i d,pow_add,pow_mul,hy,← pow_mul]
  rw [he]
  refine ((hb _).prod hr).mono ?_
  rw [mul_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc
    ((Nat.mul_le_mul_right _ hk).trans (Nat.mul_div_le i d)))

theorem Ht.mono (h : Ht M c x) (hc : c ≤ d) : Ht M d x := by
  obtain ⟨t,ht,hu,hv⟩ := h
  exact ⟨t,ht,hu.mono hc,hv.mono hc⟩

theorem Ht.one : Ht M 1 1 :=
  ⟨1,one_ne_zero,Rate.one,by rw [mul_one]; exact Rate.one⟩

theorem Ht.neg (h : Ht M c x) : Ht M c (-x) := by
  obtain ⟨t,ht,hu,hv⟩ := h
  exact ⟨t,ht,hu,by rw [mul_neg]; exact hv.neg⟩

theorem Ht.mul (h : Ht M c x) (g : Ht M d y) : Ht M (c*d) (x*y) := by
  obtain ⟨a,ha,hu,hv⟩ := h
  obtain ⟨b,hb,hs,ht⟩ := g
  exact ⟨a*b,mul_ne_zero ha hb,hu.mul hs,by rw [mul_mul_mul_comm]; exact hv.mul ht⟩

theorem Ht.add (h : Ht M c x) (g : Ht M d y) : Ht M (c*d+c*d) (x+y) := by
  obtain ⟨a,ha,hu,hv⟩ := h
  obtain ⟨b,hb,hs,ht⟩ := g
  refine ⟨a*b,mul_ne_zero ha hb,(hu.mul hs).mono (by omega),?_⟩
  rw [show a*b*(x+y) = (a*x)*b+a*(b*y) by ring]
  exact (hv.mul hs).add (hu.mul ht)

theorem Ht.inv (h : Ht M c x) (hx : x ≠ 0) : Ht M c x⁻¹ := by
  obtain ⟨a,ha,hu,hv⟩ := h
  exact ⟨a*x,mul_ne_zero ha hx,hv,by rw [mul_inv_cancel_right₀ hx]; exact hu⟩

theorem Ht.root (h : Ht M c x) (hc : 1 ≤ c) (hd : 0 < d) (hk : k ≤ d)
    (hy : y^d = x^k) : Ht M c y := by
  obtain ⟨a,ha,hu,hv⟩ := h
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (a^k) hd
  refine ⟨t,fun he => ?_,hu.root hc hd hk ht,hv.root hc hd hk ?_⟩
  · rw [he,zero_pow hd.ne'] at ht
    exact pow_ne_zero k ha ht.symm
  · rw [mul_pow,ht,hy,mul_pow]

