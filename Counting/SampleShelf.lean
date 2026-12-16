import SampleLeaf
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N : ℕ} {s : ℝ} {l : ℕ} {i : ℕ} {n : ℕ} {b : ℕ}
def leafCell (N : ℕ) (k : LeafKey) (w p : Bool) (d j i : ℕ) : ℂ :=
  if poleDigit N k i then 0 else
    (if p then (i:ℂ) else 1)*(leafPoly N k w i).coeff d*(rel N i:ℂ)^(d-j)
def leafColumn (N : ℕ) (k : LeafKey) (w p : Bool) (d j : ℕ) :=
  scan (0:ℂ) (fun i a => leafCell N k w p d j (i+1)+a) (leafM N)

theorem stepIoc (n : ℕ) : Ioc 0 (n+1) = insert (n+1) (Ioc 0 n) := by
  ext i; simp only [mem_insert,mem_Ioc]; omega

theorem leafColumnEq (hn : n ≤ leafM N) (k : LeafKey) (w p : Bool) (d j : ℕ) :
    (leafColumn N k w p d j).getD n 0 = ∑ i ∈ Ioc 0 n, leafCell N k w p d j i := by
  refine scanEq _ _ (fun t => ∑ i ∈ Ioc 0 t, leafCell N k w p d j i) (by simp) ?_ hn
  intro t
  rw [stepIoc,sum_insert (by simp)]

def leafSum (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (w p : Bool) :=
  let k := leafKey N s l
  let x := displace N (leafA N s l)
  let y := displace N (leafB N s)
  ∑ d ∈ range orders, ∑ j ∈ range (d+1), x^j*y^(d-j)*d.choose j *
    (wt N p l * (leafColumn N k w false d j).getD n 0 +
     (if p then 1/(N.sqrt:ℂ) else 0) * (leafColumn N k w true d j).getD n 0)

def leafApprox (N : ℕ) (s : ℝ) (l : ℕ) (w p : Bool) (i : ℕ) :=
  wt N p (l+i)*(leafPoly N (leafKey N s l) w i).eval (queryZ N s l i)

set_option maxHeartbeats 800000 in
theorem leafSumEq (hn : n ≤ leafM N) (s : ℝ) (l : ℕ) (w p : Bool) :
    leafSum N s l n w p = ∑ i ∈ Ioc 0 n, if poleDigit N (leafKey N s l) i then 0
      else leafApprox N s l w p i := by
  simp only [leafSum,leafColumnEq hn,mul_sum,← sum_add_distrib]
  conv_lhs => arg 2; ext d; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : poleDigit N (leafKey N s l) i
  · simp [leafCell,h]
  rw [ite_eq_right h,leafApprox,Polynomial.eval_eq_sum_range' (leafDegree _ _ _ _),mul_sum]
  apply sum_congr rfl
  intro d _
  rw [queryZ,add_pow,mul_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  cases p <;> simp [wt,leafCell,h] <;> ring

def leafRest (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) := Ioc l (l+n) \ selected N s l n

theorem leafShift (hn : n ≤ leafM N) (s : ℝ) (l : ℕ) (w p : Bool) :
    leafSum N s l n w p = ∑ b ∈ leafRest N s l n, leafApprox N s l w p (b-l) := by
  rw [leafSumEq hn]
  simp only [← ite_not (poleDigit _ _ _),← sum_filter]
  refine sum_bij (fun i _ => l+i) ?_ ?_ ?_ ?_
  · simp only [leafRest,selected,mem_sdiff,mem_filter,mem_Ioc,Nat.add_sub_cancel_left]
    intros; exact ⟨by omega,by tauto⟩
  · intro a _ b _ he; exact Nat.add_left_cancel he
  · intro b hb
    simp only [leafRest,selected,mem_sdiff,mem_filter,mem_Ioc] at hb
    exact ⟨b-l,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),by tauto⟩,Nat.add_sub_of_le hb.1.1.le⟩
  · simp
theorem captureAll (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) :
    captures (selected N s l n) l (tipsAt N (leafKey N s l) n) := by
  induction n with
  | zero => simp [tipsAt,captures,selected]
  | succ n ih =>
    rw [tipsAt,tipsStepAt]
    split
    · rename_i h
      have he : selected N s l (n+1) = insert (l+(n+1)) (selected N s l n) := by
        ext j
        simp only [selected,mem_filter,mem_Ioc,mem_insert]
        by_cases hj : j = l+(n+1)
        · subst j; rw [Nat.add_sub_cancel_left]; exact iff_of_true ⟨by omega,h⟩ (Or.inl rfl)
        by_cases hp : poleDigit N (leafKey N s l) (j-l) <;> simp [hp,hj]; omega
      rw [he]
      apply tipsStep ih
      intro j hj
      have := (mem_Ioc.mp (mem_filter.mp hj).1).2
      omega
    · rename_i h
      have he : selected N s l (n+1) = selected N s l n := by
        ext j
        simp only [selected,mem_filter,mem_Ioc]
        by_cases hj : j = l+(n+1)
        · subst j; simp [h]
        by_cases hp : poleDigit N (leafKey N s l) (j-l) <;> simp [hp]; omega
      rw [he]; exact ih

def leafNear (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (w p : Bool) :=
  match (tipsTable N (leafKey N s l)).getD n Tips.empty with
  | .empty => 0
  | .one a => targetRow N s w p (l+a)
  | .many a b c => arrayRow N s w p (extract (angle N s) (l+a) (l+b) (l+c))

theorem tipsEq (hn : n ≤ leafM N) (s : ℝ) (l : ℕ) (w p : Bool) :
    leafNear N s l n w p = stripValue N s w p (selected N s l n) := by
  have h := captureAll N s l n
  rw [leafNear,tipsTable,scanEq Tips.empty (tipsStepAt N (leafKey N s l)) (tipsAt N (leafKey N s l)) rfl (fun _ => rfl) hn]
  cases he : tipsAt N (leafKey N s l) n with
  | empty => rw [he] at h; simp [show selected N s l n = ∅ from h,stripValue,tryRow]
  | one a => rw [he] at h; simp [show selected N s l n = {l+a} from h,stripValue,tryRow]
  | many a b c => rw [he] at h; rw [stripValue,detectAny (show Extremes _ (l+a) (l+b) (l+c) from h)]
theorem leafFarError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℝ) (w p : Bool) :
    let S := leafRest N s l n
    ‖leafSum N s l n w p - ∑ i ∈ S, targetRow N s w p i‖ ≤ S.card*(tolerance N s/N.sqrt) := by
  intro S
  rw [leafShift hn,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_sdiff.mp hi).1
  have hf : ¬ poleDigit N (leafKey N s l) (i-l) :=
    fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
  have he := leafError hN (by omega : i-l ≤ leafM N) hf w
  rw [Nat.add_sub_of_le hl.le] at he
  rw [leafApprox,Nat.add_sub_of_le hl.le,targetRow,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (wtBound N p (hu.trans hr))).trans he

def leafRead (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (w p : Bool) := leafNear N s l n w p + leafSum N s l n w p

theorem leafReadError (hN : 2^32 ≤ N) (hn : n ≤ leafM N) (hr : l+n ≤ N.sqrt)
    (s : ℝ) (w p : Bool) :
    ‖leafRead N s l n w p - segment (targetRow N s w p) l (l+n)‖ ≤ tolerance N s := by
  have hu : selected N s l n ⊆ Ioc l (l+n) := filter_subset _ _
  have he := norm_add_le_of_le (leafNearError hN hn hr s w p) (leafFarError hN hn hr s w p)
  unfold leafRest at he
  rw [← add_sub_add_comm,add_comm (∑ b ∈ selected N s l n, targetRow N s w p b),
      sum_sdiff hu,← add_mul,add_comm ((selected N s l n).card:ℝ),← Nat.cast_add,
      card_sdiff_add_card_eq_card hu,Nat.card_Ioc,Nat.add_sub_cancel_left] at he
  rw [leafRead,tipsEq hn]
  have hk := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hp := tolPos N s
  refine he.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ N.sqrt by omega) :
    (n:ℝ) ≤ N.sqrt) (by positivity)).trans_eq ?_)
  field_simp
theorem leafKeyFits (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℝ) :
    leafKey N s l ∈ leafKeys N := by
  have hr : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have he (x : ℝ) : |x/leafD N| = 16384*|x| *growthR N^3 := by
    rw [abs_div,abs_of_pos (show 0 < leafD N from half_pos (gPositive N))]
    unfold leafD leafG leafH
    ring_nf; rw [inv_inv]
  refine mem_product.mpr ⟨mem_product.mpr ⟨leafFit ?_,leafFit ?_⟩,
    mem_product.mpr ⟨leafFit ?_,mem_singleton.mpr ?_⟩⟩
  · rw [he]
    simp [leafA,phaseRate,tag,radEq]
    linarith only [mul_le_mul_of_nonneg_right (abs_sub_round (angle N s*l))
      (show 0 ≤ growthR N^3 by positivity),one_le_pow₀ (n:=3) hr]
  · rw [he]
    simp [leafA,phaseRate]
    have hi := leafImag hn hl
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)] at hi
    linarith only [hi]
  · rw [he]
    simp [leafB,phaseRate,radEq,abs_mul]
    have hh := mul_le_mul (abs_sub_round (angle N s)) (leafLength N) (by positivity) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ growthR N^3 by positivity),one_le_pow₀ (n:=5) hr]
  · simp [leafKey,leafDigit,leafB,phaseRate,Line.leafB,Line.phaseRate]
structure Shelf where
  tips : Array Tips
  coeffs : Array (Array (Array ℂ × Array ℂ))

def fillShelf (N : ℕ) (w : Bool) (k : LeafKey) : Shelf :=
  ⟨tipsTable N k, Array.ofFn fun d : Fin orders =>
    Array.ofFn fun j : Fin (d.val+1) =>
      (leafColumn N k w false d j,leafColumn N k w true d j)⟩
abbrev Cabinet := Array (Array (Array Shelf))
def fillCache (N : ℕ) (w : Bool) : Cabinet :=
  axisStore (8193*rad N^3) fun a =>
  axisStore 16385 fun b =>
  axisStore (16385*rad N^5) fun c =>
  fillShelf N w ((a,b),(c,(leafDigit N (Line.leafB N 0)).2))

def lookupShelf (N : ℕ) (T : Cabinet) (k : LeafKey) : Shelf :=
  let U := axisRead (8193*rad N^3) T #[] k.1.1
  let V := axisRead 16385 U #[] k.1.2
  axisRead (16385*rad N^5) V ⟨#[],#[]⟩ k.2.1

theorem lookupShelfEq (hn : 2^32 ≤ N) (hl : l ≤ N.sqrt) (s : ℝ) (w : Bool) :
    lookupShelf N (fillCache N w) (leafKey N s l) = fillShelf N w (leafKey N s l) := by
  have h := leafKeyFits hn hl s
  simp only [leafKeys,mem_product,mem_singleton] at h
  simp only [lookupShelf,fillCache,axisExact _ _ h.1.1,axisExact _ _ h.1.2,axisExact _ _ h.2.1,← h.2.2]

def shelfFar (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (p : Bool) (T : Shelf) :=
  let x := displace N (leafA N s l)
  let y := displace N (leafB N s)
  ∑ d ∈ range orders, ∑ j ∈ range (d+1),
    let C := (T.coeffs.getD d #[]).getD j (#[],#[])
    x^j*y^(d-j)*d.choose j * (wt N p l * C.1.getD n 0 +
      (if p then 1/(N.sqrt:ℂ) else 0)*C.2.getD n 0)

def shelfRead (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (w p : Bool) (T : Shelf) :=
  (match T.tips.getD n Tips.empty with
  | .empty => 0
  | .one a => targetRow N s w p (l+a)
  | .many a b c => arrayRow N s w p (extract (angle N s) (l+a) (l+b) (l+c))) +
  shelfFar N s l n p T
theorem shelfReadEq (N : ℕ) (s : ℝ) (l : ℕ) (n : ℕ) (w p : Bool) :
    shelfRead N s l n w p (fillShelf N w (leafKey N s l)) = leafRead N s l n w p := by
  unfold shelfRead leafRead
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro j hj
  dsimp only [fillShelf]
  rw [tabGet _ _ (mem_range.mp hd)]
  dsimp only
  rw [tabGet _ _ (mem_range.mp hj)]

end Rectangles.Analysis.Line.Nodal
