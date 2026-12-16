import LineBox
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {a b c l r : ℕ} {t δ : ℝ}

theorem stepOnLine (hab : a < b) (hbc : b ≤ c)
    (ha : band t δ a)  (hc : band t δ c)
    (hd : ((b:ℤ)-a)*(tag t c-tag t a) = ((c:ℤ)-a)*(tag t b-tag t a))
    (first : ∀ i, a < i → i ≤ c → band t δ i → b ≤ i) :
    (c-a) % (b-a) = 0 := by
  let q := (c-a)/(b-a)
  let y := a+(c-a)%(b-a)
  have hy : y < b := by have := Nat.mod_lt (c-a) (by omega : 0 < b-a); unfold y; omega
  have hy' : a ≤ y := by unfold y; omega
  have eq : ((y:ℤ)-a) = ((c:ℤ)-a) - q*((b:ℤ)-a) := by
    have hh : y-a+q*(b-a) = c-a := by
      unfold y q
      rw [Nat.add_sub_cancel_left,mul_comm, Nat.mod_add_div]
    have he := congrArg (fun x : ℕ => (x:ℤ)) hh
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (hab.le.trans hbc),Nat.cast_sub hab.le,
      Nat.cast_sub hy'] at he
    omega
  have hx : band t δ y := by
    refine between (v := tag t c - q*(tag t b-tag t a)) hy' (hy.le.trans hbc) (hab.trans_le hbc) ha hc ?_
    rw [eq]
    linear_combination q*hd
  by_contra hn
  exact (not_le.mpr hy) (first y (by unfold y; omega) (by omega) hx)

theorem onLine (h : Extremes (strip t δ l r) a b c)
    (hz : ∀ i ∈ strip t δ l r, detZ ((c:ℤ)-a) (tag t c-tag t a) ((i:ℤ)-a) (tag t i-tag t a) = 0) :
    support (extract t a b c) = strip t δ l r ∧
    index (extract t a b c) (extract t a b c).last = c ∧
    (extract t a b c).base + (extract t a b c).delta * (extract t a b c).last = tag t c := by
  obtain ⟨ha',ha⟩ := mem_filter.mp h.lo
  obtain ⟨hc',hc⟩ := mem_filter.mp h.hi
  have hl := (mem_Icc.mp ha').1
  have hr := (mem_Icc.mp hc').2
  have hab := h.lt
  have hbc := (h.bounds _ h.next).2
  have eq (i : ℕ) (hi : i ∈ strip t δ l r) :
      ((b:ℤ)-a)*(tag t i-tag t a) = ((i:ℤ)-a)*(tag t b-tag t a) := by
    apply mul_left_cancel₀ (show (c:ℤ)-a ≠ 0 by omega)
    have h1 := hz b h.next
    have h2 := hz i hi
    unfold detZ at h1 h2
    linear_combination ((b:ℤ)-a)*h2 - ((i:ℤ)-a)*h1
  have dvd (i : ℕ) (hi : i ∈ strip t δ l r) : (b-a) ∣ i-a := by
    obtain ⟨hx,hy⟩ := h.bounds _ hi
    by_cases hz : a = i
    · simp [hz]
    apply Nat.dvd_of_mod_eq_zero
    apply stepOnLine hab (h.second i hi (by omega)) ha (mem_filter.mp hi).2 (eq i hi)
    intro j hj hj' hh
    exact h.second j (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hh⟩) hj
  let q := (c-a)/(b-a)
  have he : (b-a)*q = c-a := Nat.mul_div_cancel' (dvd _ h.hi)
  have he' : ((b:ℤ)-a)*q = (c:ℤ)-a := by
    have hh := congrArg (fun x : ℕ => (x:ℤ)) he
    simpa only [Nat.cast_mul,Nat.cast_sub hab.le,Nat.cast_sub (hab.le.trans hbc)] using hh
  have ht := eq c h.hi
  have hf : tag t a + (tag t b-tag t a)*q = tag t c := by
    apply mul_left_cancel₀ (show (b:ℤ)-a ≠ 0 by omega)
    rw [← he'] at ht
    linear_combination -ht
  refine ⟨?_,by change a+(b-a)*q = c; omega,hf⟩
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hj' : j ≤ q := Nat.le_of_lt_succ (mem_range.mp hj)
    let y := a+(b-a)*j
    have hm := Nat.mul_le_mul_left (b-a) hj'
    have h1 : a ≤ y := by unfold y; omega
    have h2 : y ≤ c := by unfold y; omega
    change y ∈ strip t δ l r
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    refine between (v := tag t a + (tag t b-tag t a)*j) h1 h2 (hab.trans_le hbc) ha hc ?_
    unfold y
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hab.le]
    linear_combination -(j:ℤ)*ht
  · intro hi
    have hx := (h.bounds i hi).1
    have hy := (h.bounds i hi).2
    refine mem_image.mpr ⟨(i-a)/(b-a),mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hy a))),?_⟩
    change a+(b-a)*((i-a)/(b-a)) = i
    rw [Nat.mul_div_cancel' (dvd i hi)]
    omega


theorem stripBox (h : Extremes (strip t δ l r) a b c) :
    (support (extract t a b c) = strip t δ l r ∧
     index (extract t a b c) (extract t a b c).last = c ∧
     (extract t a b c).base + (extract t a b c).delta * (extract t a b c).last = tag t c) ∨
    (∃ B : Finset (ℤ × ℤ), ∃ f : ℕ → ℤ × ℤ, Set.InjOn f ↑(strip t δ l r) ∧
      (∀ i ∈ strip t δ l r, f i ∈ B) ∧ (B.card:ℝ) ≤ 12*((r:ℝ)-l)*δ) := by
  let W := (c:ℤ)-a
  let Y := tag t c-tag t a
  let X := fun i : ℕ => (i:ℤ)-a
  let Z := fun i : ℕ => tag t i-tag t a
  by_cases hz : ∀ i ∈ strip t δ l r, detZ W Y (X i) (Z i) = 0
  · exact Or.inl (onLine h hz)
  push Not at hz
  have hw : 0 < W := by
    have := h.lt.trans_le (h.bounds _ h.next).2
    unfold W
    omega
  have hb (i : ℕ) (hi : i ∈ strip t δ l r) : 0 ≤ X i ∧ X i ≤ W := by
    obtain ⟨h1,h2⟩ := h.bounds _ hi
    unfold X W
    omega
  have hd (i : ℕ) (hi : i ∈ strip t δ l r) :
      |(detZ W Y (X i) (Z i):ℝ)| ≤ 2*((r:ℝ)-l)*δ := by
    have ha := (mem_filter.mp h.lo).2
    have hc := (mem_filter.mp h.hi).2
    have ht := (mem_filter.mp hi).2
    unfold band at ha hc ht
    have hm : 0 ≤ δ := (abs_nonneg _).trans ht
    have h1 : (a:ℝ) ≤ i := by exact_mod_cast (h.bounds _ hi).1
    have h2 : (i:ℝ) ≤ c := by exact_mod_cast (h.bounds _ hi).2
    have h3 : (l:ℝ) ≤ a := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h.lo).1).1
    have h4 : (c:ℝ) ≤ r := by exact_mod_cast (mem_Icc.mp (mem_filter.mp h.hi).1).2
    have he : (detZ W Y (X i) (Z i):ℝ) =
        ((c:ℝ)-i)*(t*a-tag t a)+((i:ℝ)-a)*(t*c-tag t c)-((c:ℝ)-a)*(t*i-tag t i) := by
      unfold detZ W Y X Z
      push_cast
      ring
    rw [he]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h1),
      abs_of_nonneg (sub_nonneg.mpr h2),abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]
    exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr h2))
      (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h1)))
      (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (h1.trans h2)))).trans
        (by linarith only [mul_le_mul_of_nonneg_right (sub_le_sub h4 h3) hm])
  obtain ⟨B,hf,hm,hc⟩ := boxBound X Z (by intro i _ j _ he; unfold X at he; omega) hw hb hd hz
  exact Or.inr ⟨B,_,hf,hm,by linarith⟩
end Rectangles.Analysis.Line
