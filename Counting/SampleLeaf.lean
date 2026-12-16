import SampleRow
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N : ℕ} {s : ℝ} {l : ℕ} {i : ℕ}
def phaseRate (N : ℕ) (s : ℝ) : ℂ := ⟨angle N s,depth N/(2*π)⟩
def leafA (N : ℕ) (s : ℝ) (l : ℕ) := phaseRate N s*l - tag (angle N s) l
def leafB (N : ℕ) (s : ℝ) := (phaseRate N s - (round (angle N s):ℂ))*leafM N
def leafKey (N : ℕ) (s : ℝ) (l : ℕ) : LeafKey := (leafDigit N (leafA N s l),leafDigit N (leafB N s))
def liftLeaf (N : ℕ) (s : ℝ) (l : ℕ) (i : ℕ) : ℤ :=
  tag (angle N s) l + round (angle N s)*i + centerLift N (leafKey N s l) i
def queryZ (N : ℕ) (s : ℝ) (l : ℕ) (i : ℕ) :=
  displace N (leafA N s l) + displace N (leafB N s) * (rel N i:ℂ)
theorem queryInside (hi : i ≤ leafM N) (s : ℝ) (l : ℕ) : ‖queryZ N s l i‖ ≤ 1 := by
  unfold queryZ
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (relRange hi).1]
  exact (add_le_add (dispBound _ _) (mul_le_of_le_one_right (norm_nonneg _) (relRange hi).2 |>.trans
    (dispBound _ _))).trans_eq (by norm_num)

theorem leafIdentity (N : ℕ) (s : ℝ) (l : ℕ) (i : ℕ) :
    let k := leafKey N s l
    basePoint N k i + leafG N * queryZ N s l i - (centerLift N k i:ℂ) =
    phaseRate N s * ((l+i:ℕ):ℂ) - liftLeaf N s l i := by
  intro k
  have hg : (leafG N:ℂ) ≠ 0 := by exact_mod_cast (gPositive N).ne'
  have hm : (leafM N:ℂ) ≠ 0 := by exact_mod_cast (show leafM N ≠ 0 from (balanced N).pos.ne')
  simp only [basePoint,k,leafKey,queryZ,displace,rel,Complex.ofReal_div,Complex.ofReal_natCast,
    liftLeaf,Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_add]
  rw [mul_add,mul_div_cancel₀ _ hg,← mul_assoc,mul_div_cancel₀ _ hg]
  unfold leafA leafB
  field_simp
  ring

theorem leafDrift (s : ℝ) (l : ℕ) (hi : i ≤ leafM N) :
    |angle N s*((l+i:ℕ):ℝ)-liftLeaf N s l i - residual N (leafKey N s l) i| ≤ leafG N := by
  have hh := congrArg Complex.re (leafIdentity N s l i)
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.intCast_re,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero] at hh
  have ht := (Complex.abs_re_le_norm _).trans (queryInside hi s l)
  have he : angle N s*((l+i:ℕ):ℝ)-liftLeaf N s l i - residual N (leafKey N s l) i =
      leafG N * (queryZ N s l i).re := by
    unfold residual
    change _ = (phaseRate N s).re * _ - _ at hh
    change (phaseRate N s).re * _ - _ - _ = _
    linarith only [hh]
  rw [he,abs_mul,abs_of_pos (gPositive N)]
  exact mul_le_of_le_one_right (gPositive _).le ht
def leafPoly (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) :=
  Lagrange.interpolate univ fixed (leafTerm N k w i ∘ fixed)

theorem leafDegree (N : ℕ) (k : LeafKey) (w : Bool) (i : ℕ) :
    (leafPoly N k w i).natDegree < orders := by
  have hd : (leafPoly N k w i).degree < (orders:WithBot ℕ) := by
    simpa only [leafPoly, card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (leafTerm N k w i ∘ fixed) (s := univ) distinct.injOn
  by_cases h : leafPoly N k w i = 0
  · simp [h]
  exact (Polynomial.natDegree_lt_iff_degree_lt h).mpr hd

theorem leafExact (N : ℕ) (s : ℝ) (l : ℕ) (i : ℕ) (w : Bool) :
    leafTerm N (leafKey N s l) w i (queryZ N s l i) = source N s w (l+i) := by
  let k := leafKey N s l
  let a := basePoint N k i
  have he : Far.arg (residual N k i) (leafG N) (π*a.im) (queryZ N s l i) =
      (π:ℂ)*(phaseRate N s*((l+i:ℕ):ℂ)-liftLeaf N s l i) := by
    rw [← leafIdentity,Far.arg,residual]
    push_cast
    linear_combination (π:ℂ)*Complex.re_add_im (basePoint N (leafKey N s l) i)
  unfold leafTerm term source kernel
  rw [← phaseEq N s (l+i) (liftLeaf N s l i),Far.wave,Window.phase,← Complex.exp_nat_mul,he]
  have ht : ((2:ℕ):ℂ)*((π:ℂ)*(phaseRate N s*((l+i:ℕ):ℂ)-liftLeaf N s l i)*Complex.I) =
      phaseAt N s (l+i) (liftLeaf N s l i) := by
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,phaseRate,phaseAt,angle,turns] <;>
      field_simp [Real.pi_ne_zero]
  rw [ht]

theorem leafAllowance (hn : 2^32 ≤ N) (s : ℝ) (w : Bool) :
    budgetCell (8*growthR N) (leafH N) w ≤ tolerance N s/N.sqrt := by
  have hN : 2 ≤ N := by omega
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr' : 0 < growthR N := by unfold growthR; positivity
  let H := leafH N
  have hp := hPositive N
  have hc : H⁻¹ ≤ 4*N := by
    unfold H leafH
    rw [inv_div,div_one,← radEq]
    have h := (scaleFacts hn).1
    unfold baseScale at h
    exact_mod_cast (show 512*rad N^2 ≤ 4*N by have := Nat.sqrt_le_self N; omega)
  apply (le_div_iff₀ (by positivity : 0 < (N.sqrt:ℝ))).mpr
  rw [mul_comm]
  have he := sufficient hn s H hp hc w
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have ha : 0 ≤ capF w H := by unfold capF; split <;> positivity
  have hh := le_refl (2*(N.sqrt:ℝ)*capF w H)
  change N.sqrt * budgetCell (8*growthR N) H w ≤ tolerance N s
  rw [budgetCell,show (4:ℝ)/(8*growthR N) = (2*growthR N)⁻¹ by field_simp; ring,inv_pow]
  let a := (2*growthR N)^orders
  change (N.sqrt:ℝ)*(2*a⁻¹*capF w H) ≤ _
  rw [show (N.sqrt:ℝ)*(2*a⁻¹*capF w H) = 2*N.sqrt*capF w H/a by ring,div_le_iff₀ (by unfold a; positivity)]
  exact (hh.trans he).trans_eq (mul_comm _ _)
theorem leafError (hn : 2^32 ≤ N) (hi : i ≤ leafM N)
    (hf : ¬poleDigit N (leafKey N s l) i) (w : Bool) :
    ‖(leafPoly N (leafKey N s l) w i).eval (queryZ N s l i) - source N s w (l+i)‖ ≤
      tolerance N s/N.sqrt := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have hs : Sep (leafH N) (residual N (leafKey N s l) i) (leafG N) (8*growthR N) := by
    refine ⟨hPositive _,abs_sub_round _,le_of_not_ge hf,?_⟩
    rw [abs_of_pos (gPositive N),leafG]
    exact le_of_eq (by field_simp; ring)
  rw [← leafExact]
  exact (farBound hs _ w (by linarith) (queryInside hi s l)).trans (leafAllowance hn s w)
def selected (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) := (Ioc l (l+n)).filter fun b => poleDigit N (leafKey N s l) (b-l)
def nearby (N : ℕ) (s : ℝ) (l : ℕ) (b : ℕ) :=
  (basePoint N (leafKey N s l) (b-l)).re + tag (angle N s) l +
    (round (angle N s):ℝ)*((b:ℝ)-l)
theorem nearId (s : ℝ) (hl : l ≤ b) (N : ℕ) :
    nearby N s l b - liftLeaf N s l (b-l) = residual N (leafKey N s l) (b-l) := by
  unfold nearby liftLeaf residual
  push_cast [Nat.cast_sub hl]
  ring

theorem nearTag (hn : n ≤ leafM N) (hb : b ∈ selected N s l n) :
    band (angle N s) (width N) b ∧
    nearby N s l b - tag (angle N s) b = residual N (leafKey N s l) (b-l) := by
  obtain ⟨hb',hp⟩ := mem_filter.mp hb
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hb'
  have he := leafDrift s l (show b-l ≤ leafM N by omega)
  rw [Nat.add_sub_of_le hl.le] at he
  unfold poleDigit at hp
  have hh : |angle N s*b - liftLeaf N s l (b-l)| ≤ width N := by
    apply le_trans _ (widthSmall N).1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp hp]
  unfold band tag
  rw [roundedAt hh]
  exact ⟨hh,nearId s hl.le N⟩

theorem nearBack (hn : n ≤ leafM N) (h : b ∈ Ioc l (l+n)) {a : ℤ}
    (ha : |nearby N s l b-a| ≤ leafH N) :
    b ∈ selected N s l n ∧ tag (angle N s) b = a := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  have he := leafDrift s l (show b-l ≤ leafM N by omega)
  rw [Nat.add_sub_of_le hl.le,← nearId s hl.le] at he
  refine ⟨mem_filter.mpr ⟨h,?_⟩,roundedAt (N := N) ?_⟩
  · let z := a-tag (angle N s) l-round (angle N s)*((b-l:ℕ):ℤ)
    have hz : (basePoint N (leafKey N s l) (b-l)).re-z = nearby N s l b-a := by
      unfold z nearby
      push_cast [Nat.cast_sub hl.le]
      ring
    rw [← hz] at ha
    unfold poleDigit residual centerLift
    rw [roundedAt (ha.trans (by linarith [(widthSmall N).1,gPositive N] : leafH N ≤ width N))]
    exact ha
  · apply le_trans _ (widthSmall N).1
    rw [abs_le]
    constructor <;> linarith [abs_le.mp he,abs_le.mp ha]

theorem nearAffine (N : ℕ) (s : ℝ) (hl : l ≤ b) :
    nearby N s l b = nearby N s l l +
      ((leafUnpack N (leafKey N s l).2).re/leafM N + round (angle N s))*((b:ℝ)-l) := by
  simp only [nearby,basePoint,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    rel,Nat.cast_sub hl,Nat.sub_self,Nat.cast_zero]
  ring
set_option maxHeartbeats 800000 in
theorem leafMirrors (hn : n ≤ leafM N) (s : ℝ) (l : ℕ) :
    mirrors (selected N s l n) (angle N s) := by
  intro x hx y hy z hz hxy hyz
  let t := angle N s
  have hh (i : ℕ) (hi : i ∈ selected N s l n) :
      l < i ∧ i ≤ l+n ∧ |nearby N s l i-tag t i| ≤ leafH N := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hi).1
    refine ⟨hl,hu,?_⟩
    rw [(nearTag hn hi).2]
    exact (mem_filter.mp hi).2
  obtain ⟨hx',_,hx''⟩ := hh x hx
  obtain ⟨hz',hu,hz''⟩ := hh z hz
  have hw : 4*((z:ℝ)-x)*width N < 1 := by
    have hc : (z:ℝ) ≤ x+leafM N := by exact_mod_cast (show z ≤ x+leafM N by omega)
    have hr : 0 < growthR N := by unfold growthR; positivity
    rw [width,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith [leafLength N,sq_pos_of_pos hr]
  have hd := determinant hxy hyz (nearTag hn hx).1 (nearTag hn hy).1 (nearTag hn hz).1 hw
  have hd' : ((y:ℝ)-x)*((tag t z:ℝ)-tag t x) = ((z:ℝ)-x)*((tag t y:ℝ)-tag t x) := by
    exact_mod_cast hd
  let f := fun i => nearby N s l i-tag t i
  have hc : (((z:ℤ)-x:ℤ):ℝ)*(f y-f x) = (((y:ℤ)-x:ℤ):ℝ)*(f z-f x) := by
    unfold f
    rw [nearAffine N s hx'.le,nearAffine N s hz'.le,nearAffine N s (by omega : l ≤ y)]
    push_cast
    linear_combination hd'
  have hb := convexChord (abs_le.mp hx'') (abs_le.mp hz'') (by omega) (by omega) (by omega) hc
  apply nearBack hn (mem_Ioc.mpr (by omega))
  have he : nearby N s l (x+z-y) - ((tag t x+tag t z-tag t y:ℤ):ℝ) = f x+f z-f y := by
    unfold f
    rw [nearAffine N s (by omega : l ≤ x+z-y),nearAffine N s hx'.le,nearAffine N s hz'.le,
      nearAffine N s (by omega : l ≤ y),Nat.cast_sub (by omega : y ≤ x+z)]
    push_cast
    ring
  rw [he]
  exact abs_le.mpr hb

theorem leafNearError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℝ) (w p : Bool) :
    let S := selected N s l n
    ‖stripValue N s w p S - ∑ i ∈ S, targetRow N s w p i‖ ≤ S.card*(tolerance N s/N.sqrt) := by
  apply mirrorsError (by omega) (leafMirrors hn s l)
  intro i hi
  obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp hi).1
  have hg : 0 < growthR N := by unfold growthR; positivity
  have hu : (N.sqrt:ℝ)*depth N ≤ 1/(32*growthR N) :=
    (lowDepth hN).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  exact ⟨by omega,by omega,short N s hu (l := 0)
    (mem_filter.mpr ⟨mem_Icc.mpr (by omega),(nearTag hn hi).1⟩)⟩

end Rectangles.Analysis.Line.Nodal
