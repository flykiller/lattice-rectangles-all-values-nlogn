import Growth

noncomputable section
namespace Rectangles.Analysis
open Finset Counts

/-- A row of the triangular sum has large multiplier x+1 and small
    multiplier y+1. The second variable ranges over 0 ≤ y < x. -/
def rowInt (w : Bool) (k : ℕ) (p : Pair) (x : ℕ) : ℤ :=
  ∑ y ∈ range x, kernel w k p (x+1,y+1)

def fiber (K T : ℕ) (w : Bool) (k x : ℕ) : ℤ :=
  if T ≤ x then ∑ p ∈ (pairs K).toFinset, rowInt w k p x else 0

def piece (K T : ℕ) (w : Bool) (k : ℕ) := exactE K 1 (cutoff 0 T) w k

theorem pairExpand (k : ℕ) (f : Pair → ℤ) :
    (∑ q ∈ (pairs k).toFinset, f q) =
      ∑ x ∈ range k, ∑ y ∈ range x, f (x+1,y+1) := by
  let s := (range k).sigma (fun x => range x)
  let g : (_ : ℕ) × ℕ → Pair := fun t => (t.1+1,t.2+1)
  have he : (pairs k).toFinset = s.image g := by
    ext q
    simp only [s,g,List.mem_toFinset,memPairs,mem_image,mem_sigma,mem_range]
    constructor
    · intro h
      exact ⟨⟨q.1-1,q.2-1⟩,⟨by dsimp; omega,by dsimp; omega⟩,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
    · rintro ⟨⟨x,y⟩,⟨h1,h2⟩,rfl⟩
      dsimp at *
      omega
  rw [he,sum_image]
  · simp only [s,g,sum_sigma]
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ h
    simpa [g] using h

theorem fiberZero (K T : ℕ) (w : Bool) (k x : ℕ) (hx : k ≤ x) :
    fiber K T w k x = 0 := by
  unfold fiber
  split
  · apply sum_eq_zero
    intro p hp
    simp only [List.mem_toFinset,memPairs] at hp
    have hl := Nat.mul_le_mul_right (x+1) (show 1 ≤ p.1 by omega)
    rw [one_mul] at hl
    apply sum_eq_zero
    intro y _
    exact ite_eq_right (by unfold m; dsimp; omega)
  · rfl

theorem fiberPos (K T : ℕ) (w : Bool) (k x : ℕ) : 0 ≤ fiber K T w k x := by
  unfold fiber
  split
  · apply sum_nonneg
    intro p _
    apply sum_nonneg
    intro y _
    unfold kernel
    split <;> first | exact le_rfl | split <;> positivity
  · exact le_rfl

theorem pieceFiber (K T : ℕ) (w : Bool) (k : ℕ) :
    piece K T w k = ∑ x ∈ range k, fiber K T w k x := by
  unfold piece
  rw [tailEq,bothSum,sum_product]
  have hev : ∀ p : Pair,
      (∑ q ∈ (pairs k).toFinset, tailPart K 1 (cutoff 0 T) (kernel w k) p q) =
      if p.1 ≤ K then (∑ x ∈ range k, if T ≤ x then rowInt w k p x else 0) else 0 := by
    intro p
    rw [pairExpand]
    by_cases hp : p.1 ≤ K
    · rw [ite_eq_left hp]
      apply sum_congr rfl
      intro x _
      by_cases hx : T ≤ x
      · simp [tailPart,cutoff,hp,hx,show ¬ x+1 ≤ T by omega,rowInt]
      · simp [tailPart,cutoff,hp,hx,show x+1 ≤ T by omega]
    · simp [tailPart,hp]
  simp_rw [hev]
  rw [← sum_filter]
  have he : ((pairs k).toFinset.filter (fun p => p.1 ≤ K)) ⊆ (pairs K).toFinset := by
    intro p hp
    simp only [mem_filter,List.mem_toFinset,memPairs] at *
    exact ⟨hp.1.1,hp.1.2.1,hp.2⟩
  rw [sum_subset he]
  · rw [sum_comm]
    apply sum_congr rfl
    intro x _
    by_cases hx : T ≤ x <;> simp [fiber,hx]
  · intro p hp hn
    simp only [mem_filter,List.mem_toFinset,memPairs] at hp hn
    have hl : k < p.1 := by omega
    apply sum_eq_zero
    intro x _
    split
    · apply sum_eq_zero
      intro y _
      have hxy := Nat.mul_le_mul_left p.1 (show 1 ≤ x+1 by omega)
      rw [mul_one] at hxy
      exact ite_eq_right (by unfold m; dsimp; omega)
    · rfl

theorem pieceGrowth (K T : ℕ) (w : Bool) :
    growth 8 (fun k => (piece K T w k : ℂ)) := by
  intro n
  dsimp only [piece]
  rw [tailEq]
  apply boundedBoth n w
  intro p q
  by_cases hp : p.1 ≤ K <;> by_cases hq : q.1 ≤ T <;> simp [tailPart,cutoff,hp,hq]

theorem swapFiber (K T : ℕ) (w : Bool) {z : ℂ} (hz : 0 < ‖z‖) (hz1 : ‖z‖ < 1) :
    (∑' k, (piece K T w k : ℂ) * z^k) =
      ∑' x, ∑' k, (fiber K T w k x : ℂ) * z^k := by
  let f (k x : ℕ) := (fiber K T w k x : ℂ) * z^k
  have hf (k x : ℕ) (hx : x ∉ range k) : f k x = 0 := by
    simp [f,fiberZero K T w k x (by simpa using hx)]
  have he (k : ℕ) : ∑' x, f k x = (piece K T w k : ℂ) * z^k := by
    rw [(hasSum_sum_of_ne_finset_zero (hf k)).tsum_eq,pieceFiber,Int.cast_sum,sum_mul]
  have hs : Summable (Function.uncurry f) := by
    apply Summable.of_norm
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
    constructor
    · intro k
      exact (hasSum_sum_of_ne_finset_zero (s := range k)
        (fun x hx => by simp [Function.uncurry,hf k x hx])).summable
    · apply (absolute (by norm_num : (0 : ℝ) ≤ 8) (pieceGrowth K T w) hz hz1).congr
      intro k
      rw [(hasSum_sum_of_ne_finset_zero (s := range k)
        (f := fun x => ‖Function.uncurry f (k,x)‖)
        (fun x hx => by simp [Function.uncurry,hf k x hx])).tsum_eq]
      have hp : 0 ≤ piece K T w k := by
        rw [pieceFiber]
        exact sum_nonneg fun _ _ => fiberPos _ _ _ _ _
      rw [Complex.norm_intCast,abs_of_nonneg (Int.cast_nonneg hp),pieceFiber,Int.cast_sum,sum_mul]
      apply sum_congr rfl
      intro x _
      simp only [Function.uncurry,f,norm_mul,norm_pow,Complex.norm_intCast,
        abs_of_nonneg (Int.cast_nonneg (fiberPos K T w k x))]
  exact (tsum_congr he).symm.trans hs.tsum_comm.symm

def row (w : Bool) (z : ℂ) (p : Pair) (x : ℕ) : ℂ :=
  ∑ y ∈ range x, (if w then (gap p (x+1,y+1) : ℂ) else 1) * z ^ m p (x+1,y+1)

theorem rowHasSum (w : Bool) (z : ℂ) (p : Pair) (x : ℕ) :
    HasSum (fun k => (rowInt w k p x : ℂ) * z^k) (row w z p x) := by
  simp only [rowInt,row,Int.cast_sum,sum_mul]
  apply hasSum_sum
  intro y _
  let q : Pair := (x+1,y+1)
  have he : (fun k => (kernel w k p q : ℂ)*z^k) =
      fun k => if k = m p q then (if w then (gap p q : ℂ) else 1)*z^(m p q) else 0 := by
    funext k
    by_cases h : k = m p q
    · subst k; simp [kernel]
    · simp [kernel,h,Ne.symm h]
  rw [show (x+1,y+1) = q from rfl,he]
  exact hasSum_ite_eq _ _

theorem fiberSeries (K T : ℕ) (w : Bool) (z : ℂ) (x : ℕ) :
    (∑' k, (fiber K T w k x : ℂ) * z^k) =
      ∑ p ∈ (pairs K).toFinset, if T ≤ x then row w z p x else 0 := by
  by_cases hx : T ≤ x
  · simp only [fiber,ite_eq_left hx,Int.cast_sum,sum_mul]
    exact (hasSum_sum fun p _ => rowHasSum w z p x).tsum_eq
  · simp [fiber,hx]

end Rectangles.Analysis
