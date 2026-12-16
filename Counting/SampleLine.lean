import RoundSamples
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
open scoped Classical
open Far Finset Metric Polynomial
open scoped Classical
variable {B R : ℝ} {z : ℂ} {k d : ℕ}
def item (R : ℝ) (v : Fixed.Samples) (d k : ℕ) : Fixed.Samples :=
  fun i => if 1/4 ≤ ‖v i + k‖ then reciprocal R (2*orders) ((v i + k)^d) else 0
def approx (B R : ℝ) (z : ℂ) (k d : ℕ) :=
  let v := nodes B R (center B R z)
  (Lagrange.interpolate univ v (item R v d k)).eval z

theorem pointError (hb : 0 < B) (hr : 1 ≤ R) (hs : B ≤ pivot z)
    (hz : -1/2 ≤ z.re) (hk : 1 ≤ k) (d : ℕ) :
    ‖approx B R z k d - pole k d z‖ ≤ 2*(1/(2*R))^orders * (2/‖z+k‖)^d := by
  have hp : 0 < R := by linarith
  have hh : 0 < mesh B R := by unfold mesh; positivity
  have hm : 4*R*mesh B R = B/32 := by unfold mesh; field_simp; ring
  have hm' : mesh B R ≤ B/128 := by nlinarith
  have hq : 0 < ‖z+k‖ := by linarith only [hs,hb,sep hz hk]
  let a := center B R z
  let v := nodes B R a
  have hi : Function.Injective v := by
    intro i j h
    exact distinct (mul_left_cancel₀ (by exact_mod_cast hh.ne' : (mesh B R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hv (i) : dist (v i) a ≤ mesh B R := by
    unfold v nodes
    rw [dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le (inside _)
  have he (u : ℂ) (hu : u ∈ closedBall a (B/16)) : ‖z+k‖/2 ≤ ‖u+k‖ :=
    neighborhood hb hr hs hz hk (mem_closedBall.mp hu)
  have hd : DifferentiableOn ℂ (pole k d) (closedBall a (B/16)) := by
    refine ((differentiableOn_id.add (differentiableOn_const (k:ℂ))).pow d).inv ?_
    intro u hu
    exact pow_ne_zero _ (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (he u hu)))
  have hF (u : ℂ) (hu : u ∈ sphere a (B/16)) : ‖pole k d u‖ ≤ (2/‖z+k‖)^d := by
    rw [pole,norm_inv,norm_pow,← inv_pow,← inv_div]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (he _ (sphere_subset_closedBall hu))) d
  have h1 : 0 < B/16 - mesh B R := by linarith
  have h2 : (B/16)/(B/16-mesh B R) ≤ 3/2 := by rw [div_le_iff₀ h1]; linarith
  have h3 : 2*mesh B R/(B/16-mesh B R) ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ h1 (by positivity)]
    linarith
  have hD := Fixed.sizeReal
  let L := (2/‖z+k‖)^d
  let δ := rate R/(2*orders)*L
  have he' (i) : ‖item R v d k i - (pole k d ∘ v) i‖ ≤ δ := by
    have hs' : 1/4 ≤ ‖v i + k‖ := by
      have h := (le_abs_self _).trans (Complex.abs_re_le_norm (z+k))
      rw [Complex.add_re,Complex.natCast_re] at h
      linarith only [h,hz,show (1:ℝ) ≤ k by exact_mod_cast hk,
        he _ (mem_closedBall.mpr ((hv i).trans (by linarith)))]
    rw [item,ite_eq_left hs']
    refine (relativeError hr (by positivity) _).trans (mul_le_mul_of_nonneg_left ?_
      (by unfold rate; positivity))
    change ‖pole k d (v i)‖ ≤ L
    unfold L
    rw [pole,norm_inv,norm_pow,← inv_pow,← inv_div]
    exact pow_le_pow_left₀ (by positivity)
      (inv_anti₀ (by positivity) (he _ (mem_closedBall.mpr ((hv i).trans (by linarith))))) d
  have he'' := diskError hh (displacement hb hr z) _ _ he'
  have hh' : orders*δ + (3/2)*(1/(2*R))^orders*L = 2*(1/(2*R))^orders*L := by
    unfold δ rate
    field_simp
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add he'' ?_).trans_eq hh')
  refine (contour _ hd (by positivity) hF hi hh.le (by linarith) (displacement hb hr z) hv).trans ?_
  rw [show ∀ x y t u : ℝ, x * (y * (t⁻¹*u)) = x/t*y*u by intros; ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul h2 (pow_le_pow_left₀ (by positivity) h3 _) (by positivity) (by norm_num)) (by positivity)
open Far Finset Polynomial
variable {B R : ℝ} {z : ℂ} {n : ℕ}

def tab (R : ℝ) (v : Fixed.Samples) (d : ℕ) (p : Bool) : ℕ → Fixed.Samples
  | 0 => 0
  | k+1 => tab R v d p k + (if p then ((k+1:ℕ):ℂ) else 1) • item R v d (k+1)

def read (B R : ℝ) (z c e : ℂ) (d n : ℕ) :=
  let v := nodes B R (center B R z)
  c * (Lagrange.interpolate univ v (tab R v d false n)).eval z +
    e * (Lagrange.interpolate univ v (tab R v d true n)).eval z

theorem readEq (B R : ℝ) (z c e : ℂ) (d n : ℕ) :
    read B R z c e d n = ∑ i ∈ range n, (c+e*((i+1:ℕ):ℂ))*approx B R z (i+1) d := by
  induction n with
  | zero => simp [read,tab]
  | succ i ih =>
    rw [sum_range_succ,← ih]
    simp only [read,tab,map_add,map_smul,eval_add,eval_smul,smul_eq_mul,ite_false,ite_true,Bool.false_eq_true,approx]
    ring

def side (B R : ℝ) (z β c e : ℂ) (d n : ℕ) :=
  (β^d)⁻¹ * read B R z c e d n
def exactSide (z β c e : ℂ) (d n : ℕ) :=
  ∑ i ∈ range n, (c+e*((i+1:ℕ):ℂ)) * ((β*(z+((i+1:ℕ):ℂ)))^d)⁻¹

theorem sideBound (hb : 0 < B) (hr : 1 ≤ R) (hs : B ≤ pivot z)
    (hz : -1/2 ≤ z.re) (β c e : ℂ) (d n : ℕ)
    (hw : ∀ i < n, ‖c+e*((i+1:ℕ):ℂ)‖ ≤ 1) :
    ‖side B R z β c e d n - exactSide z β c e d n‖ ≤
      2*(1/(2*R))^orders * ∑ i ∈ range n, (2/‖β*(z+((i+1:ℕ):ℂ))‖)^d := by
  rw [side,readEq,exactSide,mul_sum,← sum_sub_distrib,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  let k := i+1
  let w := c+e*(k:ℂ)
  have he : (β^d)⁻¹*(w*approx B R z k d) - w*((β*(z+k))^d)⁻¹ =
      (β^d)⁻¹ * (w*(approx B R z k d - pole k d z)) := by
    rw [mul_pow,mul_inv,pole]
    ring
  rw [he,norm_mul,norm_mul]
  have hw' : ‖w‖ ≤ 1 := hw _ (mem_range.mp hi)
  refine (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hw').trans
    (pointError hb hr hs hz (show 1 ≤ k by omega) d)) (norm_nonneg _)).trans_eq ?_
  rw [norm_inv,norm_pow,norm_mul,div_pow,mul_pow,div_pow]
  simp only [div_eq_mul_inv,mul_inv,k]
  ring

def keys (r : ℕ) := Icc (-257*(r:ℤ)) (257*(r:ℤ))
def code (B : ℝ) (r : ℕ) (t : ℝ) := round (t/mesh B r)
theorem codes {r : ℕ} (hr : 1 ≤ r) (hb : 0 < B) (hu : pivot z < 2*B) :
    code B r z.re ∈ keys r ∧ code B r z.im ∈ keys r := by
  have he (t : ℝ) (h : |t| < 2*B) : code B r t ∈ keys r := by
    have hh := abs_le.mp (addressBound hb (show (1:ℝ) ≤ r by exact_mod_cast hr) h)
    rw [keys,mem_Icc,code]
    constructor
    · exact_mod_cast (show -257*(r:ℝ) ≤ round (t/mesh B r) by linarith [hh.1])
    · exact_mod_cast hh.2
  unfold pivot at hu
  simp only [max_lt_iff] at hu
  exact ⟨he _ hu.2.1,he _ hu.2.2⟩

theorem countSlots (r K : ℕ) (hr : 1 ≤ r) :
    (keys r).card ^ 2 * (K+1) ≤ 515^2 * r^2 * (K+1) := by
  rw [keys,Int.card_Icc,← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
def lineRead (R : ℝ) (α β c e : ℂ) (d n : ℕ) :=
  let m := pick α β n
  let z := shift α β m
  side (scale (-z)) R (-z) (-β) (c+e*m) (-e) d m +
    atIndex α β c e d m + side (scale z) R z β (c+e*m) e d (n-m)

theorem sideUniform {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (z β c e : ℂ) (d n : ℕ)
    (hz : 0 < n → -1/2 ≤ z.re)
    (hw : ∀ i < n, ‖c+e*((i+1:ℕ):ℂ)‖ ≤ 1)
    (hp : ∀ i < n, η ≤ ‖β*(z+((i+1:ℕ):ℂ))‖) :
    ‖side (scale z) R z β c e d n - exactSide z β c e d n‖ ≤
      2*(1/(2*R))^orders * (n*(2/η)^d) := by
  by_cases hn : n = 0
  · simp [hn,side,exactSide,readEq]
  obtain ⟨hl,hu,_⟩ := scaleBounds z
  refine (sideBound hl hr hu (hz (by omega)) _ _ _ d n hw).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum (g := fun _ => (2/η)^d) ?_).trans_eq (by simp)
  intro i hi
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div₀ (by norm_num) le_rfl hη (hp i (mem_range.mp hi))) _

theorem lineError {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (α β c e : ℂ) (hβ : β ≠ 0)
    (d n : ℕ) (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1) (hp : ∀ i : ℕ, i ≤ n → η ≤ ‖α+β*i‖) :
    ‖lineRead R α β c e d n - lineSum α β c e d n‖ ≤
      2*(1/(2*R))^orders * (n*(2/η)^d) := by
  let m := pick α β n
  let z := shift α β m
  obtain ⟨hm,ha,hb⟩ := clamp α β n
  change m ≤ n at hm
  have hl := sideUniform hr hη (-z) (-β) (c+e*m) (-e) d m hb
    (by
      intro i hi
      have ht := hw (m-(i+1)) (by omega)
      rw [Nat.cast_sub (by omega : i+1 ≤ m)] at ht
      rw [show c+e*(m:ℂ)+ -e*((i+1:ℕ):ℂ) = c+e*((m:ℂ)-((i+1:ℕ):ℂ)) by ring]
      exact ht)
    (by
      intro i hi
      have ht := hp (m-(i+1)) (by omega)
      rw [Nat.cast_sub (by omega : i+1 ≤ m)] at ht
      rw [show -β*(-z+((i+1:ℕ):ℂ)) = α+β*((m:ℂ)-((i+1:ℕ):ℂ)) by
        unfold z shift; field_simp; ring]
      exact ht)
  have hu := sideUniform hr hη z β (c+e*m) e d (n-m) (fun h => ha (by change m < n; omega))
    (by
      intro i hi
      have ht := hw (m+(i+1)) (by omega)
      rw [Nat.cast_add,mul_add,← add_assoc] at ht
      exact ht)
    (by
      intro i hi
      have ht := hp (m+(i+1)) (by omega)
      rw [Nat.cast_add] at ht
      rw [show β*(z+((i+1:ℕ):ℂ)) = α+β*((m:ℂ)+((i+1:ℕ):ℂ)) by
        unfold z shift; field_simp; ring]
      exact ht)
  rw [decompose α β c e hβ d hm,lineRead]
  rw [add_sub_add_comm,add_sub_add_right_eq_sub]
  exact (norm_add_le_of_le hl hu).trans_eq (by rw [Nat.cast_sub hm]; ring)
open Metric
variable {x : ℂ}
def regularValues (w : Bool) (R : ℝ) : Fixed.Samples :=
  fun i => quant (needBits R orders) (remPart w (nodes 8 R 0 i))

def regular (w : Bool) (R : ℝ) :=
  let v := nodes 8 R 0
  Lagrange.interpolate univ v (regularValues w R)

theorem regularError {R : ℝ} (hr : 1 ≤ R) (w : Bool) (hx : ‖x‖ ≤ 1/(16*R)) :
    ‖(regular w R).eval x - remPart w x‖ ≤ 192*(1/(2*R))^orders := by
  have hp : 0 < R := by linarith
  let r := 1/(16*R)
  have he : mesh 8 R = r := by unfold mesh r; field_simp; ring
  have h1 : 0 < r := by unfold r; positivity
  have h2 : r ≤ 1/16 := div_le_div₀ (by norm_num) le_rfl (by norm_num) (by linarith)
  have hi : Function.Injective (nodes 8 R 0) := by
    intro i j h
    exact distinct (mul_left_cancel₀ (by rw [he]; exact_mod_cast h1.ne' : (mesh 8 R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hv (i) : dist (nodes 8 R 0 i) 0 ≤ r := by
    unfold nodes
    rw [zero_add,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,he,abs_of_pos h1]
    exact mul_le_of_le_one_right h1.le (inside _)
  have hd : 0 < 1/2-r := by linarith
  have ht : 2*r/(1/2-r) ≤ 1/(2*R) := by
    rw [div_le_div_iff₀ hd (by positivity)]
    have hh : r*(16*R) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hg (i) : ‖regularValues w R i - (remPart w ∘ nodes 8 R 0) i‖ ≤ stepSize (needBits R orders) :=
    quantBound _ _
  have hm : 0 < mesh 8 R := he.symm ▸ h1
  have hd' : dist x 0 ≤ mesh 8 R := by rw [he,dist_zero_right]; exact hx
  have herr := (diskError hm hd' _ _ hg).trans
    ((mul_comm _ _).le.trans (gridError hr))
  have hs : rate R + 144*(1/(2*R))^orders ≤ 192*(1/(2*R))^orders := by
    unfold rate
    linarith only [show 0 ≤ (1/(2*R))^orders by positivity]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add herr ?_).trans hs)
  refine (contour _ (remDiff w) (by norm_num) (remBound w) hi h1.le (by linarith)
    (by simpa [r] using hx : dist x 0 ≤ r) hv).trans ?_
  have hi' : (1/2-r)⁻¹ ≤ 3 := (inv_le_iff_one_le_mul₀ hd).mpr (by linarith)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul
    (pow_le_pow_left₀ (by positivity) ht orders)
    (mul_le_mul_of_nonneg_right hi' (by norm_num : (0:ℝ) ≤ 96)) (by positivity)
      (by positivity)) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  ring

theorem degreeRegular (w : Bool) {R : ℝ} (hr : 1 ≤ R) : (regular w R).natDegree < orders := by
  have hp : 0 < R := by linarith
  have hi : Function.Injective (nodes 8 R 0) := by
    intro i j h
    have hh : 0 < mesh 8 R := by unfold mesh; positivity
    exact distinct (mul_left_cancel₀ (by exact_mod_cast hh.ne' : (mesh 8 R:ℂ) ≠ 0)
      (add_left_cancel h))
  have hd : (regular w R).degree < (orders:WithBot ℕ) := by
    simpa only [regular, card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (regularValues w R) (s := univ) hi.injOn
  by_cases h : regular w R = 0
  · simp [h]
  exact (natDegree_lt_iff_degree_lt h).mpr hd

def lin (a b : ℂ) := C a + C b * Polynomial.X
def rowPoly (w : Bool) (R : ℝ) (α β c e : ℂ) :=
  lin c e * (regular w R).comp (lin α β)
def powers (j : ℕ) : ℕ → ℂ
  | 0 => 0
  | n+1 => powers j n + (n:ℂ)^j

theorem powerEq (j n : ℕ) : powers j n = ∑ i ∈ range n, (i:ℂ)^j := by
  induction n with
  | zero => simp [powers]
  | succ n ih => rw [powers,ih,sum_range_succ]

def regRead (w : Bool) (R : ℝ) (α β c e : ℂ) (n : ℕ) :=
  ∑ j ∈ range (orders+1), (rowPoly w R α β c e).coeff j * powers j (n+1)

theorem readPoly (w : Bool) {R : ℝ} (hr : 1 ≤ R) (α β c e : ℂ) (n : ℕ) :
    regRead w R α β c e n =
    ∑ i ∈ range (n+1), (c+e*i) * (regular w R).eval (α+β*(i:ℂ)) := by
  have ha (a b : ℂ) : (lin a b).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hd : (rowPoly w R α β c e).natDegree < (orders+1) := by
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_comp]
    have hb := Nat.mul_le_mul (Nat.le_of_lt_succ (degreeRegular w hr)) (ha α β)
    have hc := ha c e
    unfold orders
    omega
  unfold regRead
  simp_rw [powerEq,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← eval_eq_sum_range' hd]
  simp [rowPoly,eval_comp,lin]
def lookup (w : Bool) (R : ℝ) (α β c e : ℂ) (n : ℕ) :=
  smooth w 0 * lineRead R α β c e 2 n +
  deriv (smooth w) 0 * lineRead R α β c e 1 n +
  regRead w R α β c e n

theorem lookupError {R η : ℝ} (hr : 1 ≤ R) (hη : 0 < η) (w : Bool)
    (α β c e : ℂ) (hβ : β ≠ 0) (n : ℕ)
    (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1)
    (hp : ∀ i : ℕ, i ≤ n → η ≤ ‖α+β*i‖)
    (hu : ∀ i : ℕ, i ≤ n → ‖α+β*i‖ ≤ 1/(16*R)) :
    ‖lookup w R α β c e n - value w α β c e n‖ ≤
      ((n:ℝ)+1)*(192 + 16*(2/η)^2 + 32*(2/η)) * (1/(2*R))^orders := by
  let f := fun i : ℕ => (c+e*i)*remPart w (α+β*i)
  have he : value w α β c e n = smooth w 0 * lineSum α β c e 2 n +
      deriv (smooth w) 0 * lineSum α β c e 1 n + ∑ i ∈ range (n+1), f i := by
    rw [value,lineSum,lineSum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hh := hp i (Nat.le_of_lt_succ (mem_range.mp hi))
    rw [restore w (norm_pos_iff.mp (hη.trans_le hh))]
    unfold f atIndex
    ring
  have hg : ‖regRead w R α β c e n - ∑ i ∈ range (n+1), f i‖ ≤
      ((n:ℝ)+1)*(192*(1/(2*R))^orders) := by
    rw [readPoly w hr,← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => 192*(1/(2*R))^orders) ?_).trans_eq (by simp))
    intro i hi
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw i hi')).trans (regularError hr w (hu i hi'))
  have hx (a : ℂ) (d : ℕ) (C : ℝ) (ha : ‖a‖ ≤ C) :
      ‖a * lineRead R α β c e d n - a * lineSum α β c e d n‖ ≤
      C*(2*(1/(2*R))^orders * (n*(2/η)^d)) := by
    rw [← mul_sub,norm_mul]
    exact mul_le_mul ha (lineError hr hη α β c e hβ d n hw hp) (norm_nonneg _) ((norm_nonneg _).trans ha)
  rw [lookup,he,add_sub_add_comm,add_sub_add_comm]
  refine (norm_add_le_of_le (norm_add_le_of_le (hx _ 2 8 (smoothBound w (by norm_num)))
    (hx _ 1 16 (derivBound w))) hg).trans ?_
  have h : 0 < R := by linarith
  linarith only [show (0:ℝ) ≤ (16*(2/η)^2 + 32*(2/η))*(1/(2*R))^orders by positivity]

theorem lookupBudget {N : ℕ} (hfast : 2^32 ≤ N) (s : ℝ) (w : Bool)
    (α β c e : ℂ) (hβ : β ≠ 0) (n : ℕ)
    (hw : ∀ i : ℕ, i ≤ n → ‖c+e*i‖ ≤ 1)
    (hp : ∀ i : ℕ, i ≤ n → 1/(N:ℝ) ≤ ‖α+β*i‖)
    (hu : ∀ i : ℕ, i ≤ n → ‖α+β*i‖ ≤ 1/(16*growthR N)) :
    ‖lookup w (growthR N) α β c e n - value w α β c e n‖ ≤
      ((n:ℝ)+1)*(tolerance N s / N.sqrt) := by
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 : 0 < (N:ℝ) := by linarith
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have hr' : 0 < growthR N := by linarith
  have he := sufficient hfast s (4*N:ℝ)⁻¹ (by positivity) (by rw [inv_inv]) true
  rw [demand,div_le_iff₀ (tolPos N s)] at he
  have hx : capF true (4*N:ℝ)⁻¹ = 192*(N:ℝ)^2 := by
    change 12 / ((4*N:ℝ)⁻¹)^2 = _
    rw [inv_pow,div_inv_eq_mul]; ring
  rw [hx] at he
  refine (lookupError hr (by positivity : 0 < 1/(N:ℝ)) w α β c e hβ n hw hp hu).trans ?_
  rw [mul_assoc,one_div (2*growthR N),inv_pow,← div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_div_eq_mul_div,div_one]
  refine le_trans ?_ (he.trans_eq (mul_comm _ _))
  have hh : 192+16*(2*N:ℝ)^2+32*(2*N:ℝ) ≤ 384*(N:ℝ)^2 := by nlinarith
  exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N.sqrt)).trans_eq (by ring)

end Rectangles.Analysis.Line.Nodal
