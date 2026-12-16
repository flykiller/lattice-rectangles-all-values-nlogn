import SharedFits
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset
open scoped Classical
variable {N s m l r M : ℕ}

def dimCount (N : ℕ) := 9 + 2*((precision N+9)/10)
def shapeCodes (N : ℕ) :=
  (range (dimCount N) ×ˢ range (dimCount N)).filter
    (fun z => (gridBox (2^z.1) (2^z.2)).card ≤ 192*rad N^2)

theorem shapeCard (N : ℕ) : (shapeCodes N).card ≤ (dimCount N)^2 := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [card_product,card_range,sq]

theorem shapeIndex {a : ℕ} (h : 2^a ≤ 192*rad N^2) : a < dimCount N := by
  apply lt_of_le_of_lt (b:=8+2*((precision N+9)/10)) _ (by unfold dimCount; omega)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add,mul_comm 2 ((precision N+9)/10),pow_mul]
  exact h.trans (Nat.mul_le_mul_right _ (by decide : 192 ≤ 2^8))

theorem shapeMem (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (he : enabled N s m l r) :
    let S := (tileChart N s m l r).s
    ∃ z ∈ shapeCodes N, S.A = 2^z.1 ∧ S.B = 2^z.2 := by
  intro S
  have hs := tileSpace hm hk he.1 he.2.1
  change (gridBox S.A S.B).card ≤ _ at hs
  obtain ⟨i,hi⟩ : ∃ i : ℕ, S.A = 2^i := ⟨_,(dyadicExtent he.1).2.1⟩
  obtain ⟨j,hj⟩ : ∃ j : ℕ, S.B = 2^j := ⟨_,(dyadicExtent he.2.1).2.1⟩
  rw [hi,hj] at hs
  refine ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (shapeIndex ?_),
    mem_range.mpr (shapeIndex ?_)⟩,hs⟩,hi,hj⟩
  all_goals rw [gridCard] at hs; dsimp; nlinarith

def catalogueSize {ι : Type} (I : Finset ι) (N M : ℕ)
    (F : ι → ℕ × ℕ → VecZ × VecZ → FieldZ) :=
  ∑ i ∈ I, ∑ z ∈ shapeCodes N, storeSize N M (2^z.1) (2^z.2) (F i z)

theorem catalogueBound {ι : Type} (I : Finset ι) (N M : ℕ)
    (F : ι → ℕ × ℕ → VecZ × VecZ → FieldZ) :
    catalogueSize I N M F ≤ I.card * (dimCount N^2 *
      ((81*6*192*193)*(wideRealZ*wideZ M)^2*(precision N+1)^2 * 2^(8+(13*precision N)/15))) := by
  let c := (81*6*192*193)*(wideRealZ*wideZ M)^2*(precision N+1)^2
  have ht (i : ι) (z : ℕ × ℕ) (hz : z ∈ shapeCodes N) :
      storeSize N M (2^z.1) (2^z.2) (F i z) ≤ c * 2^(8+(13*precision N)/15) :=
    (storeBound N M _ _ (F i z) (mem_filter.mp hz).2).trans (Nat.mul_le_mul_left c (dyadicCost N))
  refine (sum_le_sum (s:=I) (fun i _ => sum_le_sum (ht i))).trans ?_
  simp only [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (shapeCard N))

theorem addressInCatalogue (hm : 0 < m) (hk : m ≤ 2*N.sqrt) (he : enabled N s m l r)
    (ha : keyRange N M (offZ N s (tileChart N s m l r)))
    (hb : keyRange N M (slZ N s (tileChart N s m l r))) :
    let C := tileChart N s m l r
    ∃ z ∈ shapeCodes N, ∃ k ∈ keysZ N M,
      C.s.A = 2^z.1 ∧ C.s.B = 2^z.2 ∧
      orderCode C.s.A C.s.B C.s.a C.s.b ∈ orderCodes (2^z.1) (2^z.2) ∧
      frameChart N s C = makeFrame N oneZ (secondZ (2^z.2)) (firstZ (2^z.1)) k := by
  intro C
  obtain ⟨z,hz,h1,h2⟩ := shapeMem hm hk he
  change C.s.A = _ at h1
  change C.s.B = _ at h2
  refine ⟨z,hz,(digitZ N (offZ N s C),digitZ N (slZ N s C)),mem_product.mpr ⟨digitMem ha,digitMem hb⟩,h1,h2,?_,?_⟩
  · rw [← h1,← h2]; exact codeMem _ _ _ _
  · rw [← h1,← h2]; rfl

end Rectangles.Analysis.Line
