import LineCount
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {a b c l r : ℕ} {t δ : ℝ}

def tag (t : ℝ) (b : ℕ) := round (t*b)
def band (t δ : ℝ) (b : ℕ) := |t*b - (tag t b:ℝ)| ≤ δ
def strip (t δ : ℝ) (l r : ℕ) := (Icc l r).filter (band t δ)

theorem determinant (hab : a < b) (hbc : b ≤ c)
    (ha : band t δ a) (hb : band t δ b) (hc : band t δ c)
    (hw : 4*((c:ℝ)-a)*δ < 1) :
    ((b:ℤ)-a)*(tag t c-tag t a) = ((c:ℤ)-a)*(tag t b-tag t a) := by
  let D := ((b:ℤ)-a)*(tag t c-tag t a) - ((c:ℤ)-a)*(tag t b-tag t a)
  have he : (D:ℝ) = ((c:ℝ)-a)*((t*b-tag t b)-(t*a-tag t a)) -
      ((b:ℝ)-a)*((t*c-tag t c)-(t*a-tag t a)) := by
    unfold D
    push_cast
    ring
  have hh (i : ℕ) (hi : band t δ i) :
      |(t*i-tag t i)-(t*a-tag t a)| ≤ 2*δ :=
    (abs_sub _ _).trans (by unfold band at *; linarith)
  have hp : (a:ℝ) ≤ b := by exact_mod_cast hab.le
  have hq : (b:ℝ) ≤ c := by exact_mod_cast hbc
  have hd : 0 ≤ δ := (abs_nonneg _).trans ha
  have he' : |(D:ℝ)| < 1 := by
    rw [he]
    refine lt_of_le_of_lt (abs_sub _ _) (lt_of_le_of_lt ?_ hw)
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hp.trans hq)),abs_of_nonneg (sub_nonneg.mpr hp)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hh b hb) (sub_nonneg.mpr (hp.trans hq)))
      (mul_le_mul (sub_le_sub_right hq _) (hh c hc) (abs_nonneg _) (sub_nonneg.mpr (hp.trans hq)))).trans_eq (by ring)
  have hD : |D| < 1 := by exact_mod_cast he'
  have := abs_lt.mp hD
  exact sub_eq_zero.mp (show D = 0 by omega)

theorem between {u v w : ℤ} (hab : a ≤ b) (hbc : b ≤ c) (hac : a < c)
    (ha : |t*a-u| ≤ δ) (hc : |t*c-w| ≤ δ)
    (he : ((c:ℤ)-a)*(v-u) = ((b:ℤ)-a)*(w-u)) : band t δ b := by
  have hp : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hq : (b:ℝ) ≤ c := by exact_mod_cast hbc
  have hm : (a:ℝ) < c := by exact_mod_cast hac
  have hh : ((c:ℝ)-a)*((v:ℝ)-u) = ((b:ℝ)-a)*((w:ℝ)-u) := by exact_mod_cast he
  refine (round_le _ v).trans ?_
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hm)
  rw [← abs_of_pos (sub_pos.mpr hm),← abs_mul,abs_of_pos (sub_pos.mpr hm)]
  rw [show ((c:ℝ)-a)*(t*b-v) = ((c:ℝ)-b)*(t*a-u) + ((b:ℝ)-a)*(t*c-w) by
    linear_combination -hh]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp),abs_of_nonneg (sub_nonneg.mpr hq)]
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hq))
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hp))).trans_eq (by ring)

theorem exactStep (hab : a < b) (hbc : b ≤ c)
    (ha : band t δ a) (hb : band t δ b) (hc : band t δ c)
    (hw : 4*((c:ℝ)-a)*δ < 1)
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
    linear_combination q*(determinant hab hbc ha hb hc hw)
  by_contra hn
  exact (not_le.mpr hy) (first y (by unfold y; omega) (by omega) hx)

def extract (t : ℝ) (a b c : ℕ) : Row :=
  ⟨a,b-a,(c-a)/(b-a),tag t a, tag t b-tag t a⟩

structure Extremes (S : Finset ℕ) (a b c : ℕ) : Prop where
  lo : a ∈ S
  next : b ∈ S
  hi : c ∈ S
  lt : a < b
  bounds : ∀ i ∈ S, a ≤ i ∧ i ≤ c
  second : ∀ i ∈ S, a < i → b ≤ i

theorem reconstruct (h : Extremes (strip t δ l r) a b c)
    (hw : 4*((r:ℝ)-l)*δ < 1) :
    support (extract t a b c) = strip t δ l r ∧
    index (extract t a b c) (extract t a b c).last = c ∧
    (extract t a b c).base + (extract t a b c).delta * (extract t a b c).last = tag t c := by
  obtain ⟨ha',ha⟩ := mem_filter.mp h.lo
  obtain ⟨_,hb⟩ := mem_filter.mp h.next
  obtain ⟨hc',hc⟩ := mem_filter.mp h.hi
  have hl := (mem_Icc.mp ha').1
  have hr := (mem_Icc.mp hc').2
  have hab := h.lt
  have hbc := (h.bounds _ h.next).2
  have hd : 0 ≤ δ := (abs_nonneg _).trans ha
  have hw' (i : ℕ) (hi : i ≤ c) : 4*((i:ℝ)-a)*δ < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ hd) hw
    linarith [show (i:ℝ) ≤ r by exact_mod_cast hi.trans hr,show (l:ℝ) ≤ a by exact_mod_cast hl]
  have dvd (i : ℕ) (hi : i ∈ strip t δ l r) : (b-a) ∣ i-a := by
    obtain ⟨hx,hy⟩ := h.bounds _ hi
    by_cases hz : a = i
    · simp [hz]
    apply Nat.dvd_of_mod_eq_zero
    apply exactStep hab (h.second i hi (by omega)) ha hb (mem_filter.mp hi).2 (hw' i hy)
    intro j hj hj' hh
    exact h.second j (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hh⟩) hj
  let q := (c-a)/(b-a)
  have he : (b-a)*q = c-a := Nat.mul_div_cancel' (dvd _ h.hi)
  have he' : ((b:ℤ)-a)*q = (c:ℤ)-a := by
    have hh := congrArg (fun x : ℕ => (x:ℤ)) he
    simpa only [Nat.cast_mul,Nat.cast_sub hab.le,Nat.cast_sub (hab.le.trans hbc)] using hh
  have ht := determinant hab hbc ha hb hc (hw' c le_rfl)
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

def tryRow (t : ℝ) (S : Finset ℕ) : List Row :=
  if h : S.Nonempty then
    let a := S.min' h
    if h' : (S.erase a).Nonempty then [extract t a ((S.erase a).min' h') (S.max' h)] else []
  else []

theorem detected (h : Extremes (strip t δ l r) a b c) :
    tryRow t (strip t δ l r) = [extract t a b c] := by
  let S := strip t δ l r
  have hn : S.Nonempty := ⟨a,h.lo⟩
  have h1 : S.min' hn = a := le_antisymm (min'_le _ _ h.lo) (h.bounds _ (min'_mem _ _)).1
  have h2 : S.max' hn = c := le_antisymm (h.bounds _ (max'_mem _ _)).2 (le_max' _ _ h.hi)
  have he : b ∈ S.erase a := mem_erase.mpr ⟨h.lt.ne',h.next⟩
  have he' : (S.erase a).Nonempty := ⟨b,he⟩
  have h3 : (S.erase a).min' he' = b := by
    refine le_antisymm (min'_le _ _ he) ?_
    have hm := mem_erase.mp (min'_mem _ he')
    exact h.second _ hm.2 (lt_of_le_of_ne (h.bounds _ hm.2).1 hm.1.symm)
  change tryRow t S = _
  rw [tryRow,dite_eq_left hn]
  dsimp only
  simp only [h1,h2,dite_eq_left he',h3]

open Far Safe Real
def angle (N s : ℕ) : ℝ := (s:ℝ)/grid N
def width (N : ℕ) := 1/(256*(growthR N)^2)
def select (N : ℕ) : Plan := fun s S =>
  tryRow (angle N s) (S.filter (band (angle N s) (width N)))

theorem short (N s : ℕ) (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N))
    (hi : a ∈ strip (angle N s) (width N) l r) :
    ‖phaseAt N s a (tag (angle N s) a)‖ ≤ 1/(16*growthR N) := by
  have hm : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hh : 0 < growthR N := by linarith
  have hd : 0 ≤ depth N := by unfold depth; positivity
  have ha := mul_le_mul_of_nonneg_right
    (show (a:ℝ) ≤ r by exact_mod_cast (mem_Icc.mp (mem_filter.mp hi).1).2) hd
  have ht := (mem_filter.mp hi).2
  have he : turns N s a = angle N s * a := by unfold angle turns; ring
  rw [phaseAt,he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,abs_mul _ (2*π),abs_of_pos (by positivity : 0 < 2*π),
    abs_of_nonneg (by positivity : 0 ≤ (a:ℝ)*depth N)]
  have hw : width N ≤ 1/(256*growthR N) := by
    exact div_le_div₀ (by norm_num) le_rfl (by positivity) (by nlinarith)
  have hy := mul_le_mul (le_trans ht hw) (by linarith [pi_lt_d4] : 2*π ≤ 8) (by positivity) (by positivity)
  have hz : 1/(32*growthR N)+1/(256*growthR N)*8 = 1/(16*growthR N) := by field_simp; ring
  exact (add_le_add (ha.trans hu) hy).trans_eq hz

theorem extractedGood (N s : ℕ) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N))
    (hw : (r:ℝ)-l ≤ (growthR N)^2)
    (h : Extremes (strip (angle N s) (width N) l r) a b c) :
    let row := extract (angle N s) a b c
    good N s row ∧ support row = strip (angle N s) (width N) l r := by
  have hh : 0 < growthR N := by unfold growthR; positivity
  have he : 4*((r:ℝ)-l)*width N < 1 := by
    rw [width,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨h1,h2,h3⟩ := reconstruct h he
  refine ⟨⟨?_,Nat.sub_pos_of_lt h.lt,?_,short N s hu h.lo,?_⟩,h1⟩
  · exact hl.trans (mem_Icc.mp (mem_filter.mp h.lo).1).1
  · rw [h2]
    exact (mem_Icc.mp (mem_filter.mp h.hi).1).2.trans hr
  · rw [affine,h2,h3]
    exact short N s hu h.hi

theorem used (N s : ℕ) (hl : 1 ≤ l) (hr : r ≤ N.sqrt)
    (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N)) (hw : (r:ℝ)-l ≤ (growthR N)^2)
    (h : Extremes (strip (angle N s) (width N) l r) a b c) (w p : Bool) :
    evaluateRows N s w p (select N s (Icc l r)) (Icc l r) =
    arrayRow N s w p (extract (angle N s) a b c) +
      ∑ i ∈ Icc l r \ strip (angle N s) (width N) l r, targetRow N s w p i := by
  obtain ⟨hg,hs⟩ := extractedGood N s hl hr hu hw h
  have hh : select N s (Icc l r) = [extract (angle N s) a b c] := detected h
  rw [hh,evaluateRows,ite_eq_left ⟨hg,hs.symm ▸ (filter_subset _ _)⟩,hs,evaluateRows]

def run (N n : ℕ) := linePathCount (select N) N n
theorem runCorrect {N n : ℕ} (hn : n ≤ N) :
    run N n = ((Geometry.rectangles n).card : ℤ) := linePathCountCorrect _ hn
#print axioms runCorrect
end Rectangles.Analysis.Line
