import RoundRow
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
set_option maxRecDepth 8192
open scoped Classical
open Polynomial
open Far Safe Real Finset
variable {N b l r a : ℕ} {s : ℝ}
def angle (_N : ℕ) (s : ℝ) := s
def turns (_N : ℕ) (s : ℝ) (i : ℕ) := s*i
def source (N : ℕ) (s : ℝ) (w : Bool) (b : ℕ) := kernel w (rawPhase N s b)
def targetRow (N : ℕ) (s : ℝ) (w p : Bool) (b : ℕ) := wt N p b * source N s w b
def phaseAt (N : ℕ) (s : ℝ) (b : ℕ) (l : ℤ) : ℂ :=
  -((b:ℝ)*depth N:ℝ) + ((turns N s b - (l:ℝ)) * (2*π):ℝ)*Complex.I
def α (N : ℕ) (s : ℝ) (r : Row) := phaseAt N s r.start r.base
def β (N : ℕ) (s : ℝ) (r : Row) := phaseAt N s r.step r.delta
def good (N : ℕ) (s : ℝ) (r : Row) := 0 < r.start ∧ 0 < r.step ∧ index r r.last ≤ N.sqrt ∧
    ‖α N s r‖ ≤ 1/(16*growthR N) ∧ ‖α N s r + β N s r*r.last‖ ≤ 1/(16*growthR N)
theorem phaseEq (N : ℕ) (s : ℝ) (b : ℕ) (l : ℤ) :
    Complex.exp (phaseAt N s b l) = Complex.exp (rawPhase N s b) := by
  have he : phaseAt N s b l = rawPhase N s b + ((-l:ℤ):ℂ)*(2*π*Complex.I) := by
    unfold phaseAt rawPhase turns
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
theorem affine (N : ℕ) (s : ℝ) (r : Row) (i : ℕ) :
    α N s r + β N s r * i = phaseAt N s (index r i) (r.base+r.delta*i) := by
  unfold α β phaseAt index turns
  push_cast
  ring
theorem minPhase (hN : 2 ≤ N) (s : ℝ) (hb : 0 < b) (l : ℤ) :
    1/(N:ℝ) ≤ ‖phaseAt N s b l‖ := by
  have hm : 0 < grid N := by have := (gridBounds N hN).1; omega
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : (grid N:ℝ) ≤ 4*N := by exact_mod_cast (gridBounds N hN).2.1
  have hp : 0 < depth N := by unfold depth; positivity
  have he : 1/(N:ℝ) ≤ depth N := by
    rw [depth,div_le_div_iff₀ hn (by positivity)]
    have hh : 36 ≤ 2*π*(2*((precision N:ℝ)+32)+5) := by
      linarith only [pi_gt_d4,mul_nonneg pi_pos.le (Nat.cast_nonneg (α := ℝ) (precision N))]
    linarith only [hc,mul_le_mul_of_nonneg_right hh hn.le]
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  simp [phaseAt,abs_mul,abs_of_pos hp]
  simpa only [one_div] using he.trans (le_mul_of_one_le_left hp.le (show (1:ℝ) ≤ b by exact_mod_cast hb))
def rowRead (N : ℕ) (s : ℝ) (w p : Bool) (r : Row) :=
  lookup w (growthR N) (α N s r) (β N s r) (wt N p r.start) (slope N p r) r.last

theorem rowBound (hfast : 2^32 ≤ N) (w p : Bool) {r : Row} (h : good N s r) :
    ‖rowRead N s w p r - ∑ b ∈ support r, targetRow N s w p b‖ ≤
      (support r).card * (tolerance N s / N.sqrt) := by
  have hN : 2 ≤ N := by omega
  obtain ⟨hb,hd,hk,hl,hu⟩ := h
  have hh : Function.Injective (index r) := by
    intro i j he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  have he : ∑ b ∈ support r, targetRow N s w p b =
      value w (α N s r) (β N s r) (wt N p r.start) (slope N p r) r.last := by
    rw [support,sum_image hh.injOn,value]
    apply sum_congr rfl
    intro i _
    rw [weightEq,affine,targetRow,source,kernel,kernel,phaseEq]
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hx : β N s r ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (minPhase hN s hd r.delta))
  rw [he,support,card_image_of_injective _ hh,card_range,Nat.cast_add,Nat.cast_one]
  refine lookupBudget hfast s w _ _ _ _ hx _ ?_ ?_ ?_
  · intro i hi
    rw [weightEq]
    exact wtBound _ _ ((Nat.add_le_add_left (Nat.mul_le_mul_left _ hi) _).trans hk)
  · intro i _
    rw [affine]
    exact minPhase hN s (by unfold index; omega) _
  · intro i hi
    exact ends hi hl hu
def column (R : ℝ) (K : ℕ) (v : Fin orders → ℂ) (d : ℕ) (p : Bool) :=
  scan (0:Fixed.Samples) (fun i a => a + (if p then ((i+1:ℕ):ℂ) else 1) • item R v d (i+1)) K

theorem columnEq {R : ℝ} {K n : ℕ} (hn : n ≤ K) (v : Fin orders → ℂ) (d : ℕ) (p : Bool) :
    (column R K v d p).getD n 0 = tab R v d p n :=
  scanEq (0:Fixed.Samples) (fun i a => a + (if p then ((i+1:ℕ):ℂ) else 1) • item R v d (i+1)) (tab R v d p) rfl (fun _ => rfl) hn
def cube (N d : ℕ) (p : Bool) :=
  Array.ofFn fun a : Fin (precision N+1) =>
    Array.ofFn fun i : Fin (widthA N) =>
      Array.ofFn fun j : Fin (widthA N) =>
        Words.rowRun N a i j d p

def get (N d : ℕ) (p : Bool) (z : ℂ) (n : ℕ) :=
  let a := Nat.log 2 ⌊pivot z⌋₊
  let i := addr N (code (scale z) (rad N) z.re)
  let j := addr N (code (scale z) (rad N) z.im)
  let v := nodes (scale z) (growthR N) (center (scale z) (growthR N) z)
  let values := ((((cube N d p).getD a #[]).getD i #[]).getD j #[]).getD n 0
  Lagrange.interpolate univ v (fun s => Fixed.unpack (Words.rowBits N) (values s))
theorem getEq {z : ℂ} {n : ℕ} (hz : pivot z ≤ N) (hn : n ≤ N.sqrt) {d : ℕ} (hd : d ≤ 2) (p : Bool) :
    get N d p z n =
      let v := nodes (scale z) (growthR N) (center (scale z) (growthR N) z)
      Lagrange.interpolate univ v (tab (growthR N) v d p n) := by
  obtain ⟨ha,hb,hc⟩ := scaleBounds z
  have he : Nat.log 2 ⌊pivot z⌋₊ < precision N + 1 := by
    apply Nat.lt_succ_of_le
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hh := hb.trans (hz.trans (show (N:ℝ) ≤ 2^precision N by exact_mod_cast precisionBound N))
    unfold scale at hh
    exact_mod_cast hh
  obtain ⟨hi,hj⟩ := codes (show 1 ≤ rad N by unfold rad; exact Nat.one_le_pow _ _ (by decide)) ha hc
  obtain ⟨h1,h2⟩ := addressEq hi
  obtain ⟨h3,h4⟩ := addressEq hj
  unfold get cube
  dsimp only
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left he,dite_eq_left h1,dite_eq_left h3,Option.getD_some]
  rw [← Array.getD_eq_getD_getElem?,Words.rowExact (Nat.le_of_lt_succ he) h1 h3 hd hn]
  unfold Words.coords
  simp only [lattice,h2,h4]
  simp only [center,snap,code,radEq,scale]

def lengthSum (N d : ℕ) (z c e : ℂ) (n : ℕ) :=
  c * (get N d false z n).eval z + e * (get N d true z n).eval z

theorem lengthEq {z : ℂ} {n : ℕ} (hz : pivot z ≤ N) (hn : n ≤ N.sqrt) {d : ℕ} (hd : d ≤ 2) (c e : ℂ) :
    lengthSum N d z c e n = read (scale z) (growthR N) z c e d n := by
  rw [lengthSum,getEq hz hn hd,getEq hz hn hd]; rfl

theorem shiftBound (hN : 2 ≤ N) {r : Row} (h : good N s r) :
    let a := α N s r
    let b := β N s r
    let z := shift a b (pick a b r.last)
    pivot z ≤ N ∧ pivot (-z) ≤ N ∧ r.last ≤ N.sqrt := by
  obtain ⟨_,hd,hk,hl,hu⟩ := h
  let a := α N s r
  let b := β N s r
  let m := pick a b r.last
  let z := shift a b m
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn' : 0 < (N:ℝ) := by linarith
  have he : 1/(N:ℝ) ≤ ‖b‖ := minPhase hN s hd _
  have hb : 0 < ‖b‖ := lt_of_lt_of_le (by positivity) he
  have hg : 1 ≤ growthR N := one_le_pow₀ (by norm_num)
  have ht := ends (show m ≤ r.last from min_le_left _ _) hl hu
  have h1 : ‖a + b*m‖ ≤ 1 := ht.trans (div_le_one_of_le₀ (by linarith) (by linarith))
  have hz : ‖z‖ ≤ N := by
    have hh : z = (a+b*m)/b := by
      unfold z shift
      rw [add_div,mul_comm b,mul_div_cancel_right₀ _ (norm_pos_iff.mp hb)]
    rw [hh,norm_div,div_le_iff₀ hb]
    exact h1.trans ((div_le_iff₀' hn').mp he)
  have hm : pivot z ≤ N := max_le hn (max_le
    ((Complex.abs_re_le_norm z).trans hz) ((Complex.abs_im_le_norm z).trans hz))
  have hh : r.last ≤ r.step*r.last := by simpa using Nat.mul_le_mul_right r.last hd
  refine ⟨hm,?_,by unfold index at hk; omega⟩
  change pivot (-z) ≤ _
  simpa [pivot] using hm

def arrayLine (N d : ℕ) (a b c e : ℂ) (n : ℕ) :=
  let m := pick a b n
  let z := shift a b m
  ((-b)^d)⁻¹ * lengthSum N d (-z) (c+e*m) (-e) m + atIndex a b c e d m +
    (b^d)⁻¹ * lengthSum N d z (c+e*m) e (n-m)

theorem arrayLineEq (hN : 2 ≤ N) {r : Row} (h : good N s r) {d : ℕ} (hd : d ≤ 2) (c e : ℂ) :
    arrayLine N d (α N s r) (β N s r) c e r.last =
    lineRead (growthR N) (α N s r) (β N s r) c e d r.last := by
  obtain ⟨hz,hn,hl⟩ := shiftBound hN h
  unfold arrayLine
  dsimp only
  rw [lengthEq hn ((show pick (α N s r) (β N s r) r.last ≤ r.last from min_le_left _ _).trans hl) hd,lengthEq hz ((Nat.sub_le _ _).trans hl) hd]
  rfl

def powersTable (N : ℕ) := Array.ofFn fun j : Fin (orders+1) =>
  scan (0:ℂ) (fun i a => a + (i:ℂ)^j.val) (N.sqrt+1)
def arrayReg (N : ℕ) (w : Bool) (a b c e : ℂ) (n : ℕ) :=
  ∑ j ∈ range (orders+1), (rowPoly w (growthR N) a b c e).coeff j *
    ((powersTable N).getD j #[]).getD (n+1) 0

theorem arrayRegEq (w : Bool) (a b c e : ℂ) {n : ℕ} (hn : n ≤ N.sqrt) :
    arrayReg N w a b c e n = regRead w (growthR N) a b c e n := by
  apply sum_congr rfl
  intro j hj
  rw [powersTable,Array.getD_eq_getD_getElem? (i := j),Array.getElem?_ofFn,dite_eq_left (mem_range.mp hj)]
  congr 1
  exact scanEq (0:ℂ) (fun i a => a+(i:ℂ)^j) (powers j) rfl (fun _ => rfl) (Nat.succ_le_succ hn)

def arrayRow (N : ℕ) (s : ℝ) (w p : Bool) (r : Row) :=
  let a := α N s r
  let b := β N s r
  let c := wt N p r.start
  let e := slope N p r
  smooth w 0 * arrayLine N 2 a b c e r.last +
  deriv (smooth w) 0 * arrayLine N 1 a b c e r.last +
  arrayReg N w a b c e r.last

theorem arrayRowEq (hN : 2 ≤ N) {r : Row} (h : good N s r) (w p : Bool) :
    arrayRow N s w p r = rowRead N s w p r := by
  unfold arrayRow
  dsimp only
  rw [arrayLineEq hN h (by decide : 2 ≤ 2),arrayLineEq hN h (by decide : 1 ≤ 2),arrayRegEq _ _ _ _ _ (shiftBound hN h).2.2]
  rfl
theorem short (N : ℕ) (s : ℝ) (hu : (r:ℝ)*depth N ≤ 1/(32*growthR N))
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
def stripValue (N : ℕ) (s : ℝ) (w p : Bool) (S : Finset ℕ) :=
  match tryRow (angle N s) S with
  | [] => if h : S.Nonempty then targetRow N s w p (S.min' h) else 0
  | row::_ => arrayRow N s w p row
variable {sample : ℝ} {S : Finset ℕ}
theorem mirrorsError (hfast : 2^32 ≤ N) (hm : mirrors S (angle N sample))
    (hbound : ∀ i ∈ S, 0 < i ∧ i ≤ N.sqrt ∧
      ‖phaseAt N sample i (tag (angle N sample) i)‖ ≤ 1/(16*growthR N)) (w p : Bool) :
    ‖stripValue N sample w p S - ∑ i ∈ S, targetRow N sample w p i‖ ≤
      S.card*(tolerance N sample/N.sqrt) := by
  have hN : 2 ≤ N := by omega
  by_cases hh : 1 < S.card
  · obtain ⟨a,b,c,h⟩ := extremesExist S hh
    obtain ⟨hs,hi,ht⟩ := mirrorsSupport h hm
    have hg : good N sample (extract (angle N sample) a b c) := by
      refine ⟨(hbound a h.lo).1,Nat.sub_pos_of_lt h.lt,?_,(hbound a h.lo).2.2,?_⟩
      · rw [hi]; exact (hbound c h.hi).2.1
      · rw [affine,hi,ht]
        exact (hbound c h.hi).2.2
    have he := rowBound hfast w p hg
    rw [hs] at he
    rw [stripValue,detectAny h]
    rw [← arrayRowEq hN hg w p] at he
    exact he
  · have hs : S.card ≤ 1 := by omega
    have he : stripValue N sample w p S = ∑ i ∈ S, targetRow N sample w p i := by
      rw [stripValue,smallRow _ _ hs]
      dsimp only
      split
      · rename_i hn
        exact (sum_eq_single_of_mem (S.min' hn) (min'_mem S hn)
          (fun i hi hne => (hne (card_le_one.mp hs _ hi _ (min'_mem S hn))).elim)).symm
      · rename_i hn
        simp [not_nonempty_iff_eq_empty.mp hn]
    rw [he,sub_self,norm_zero]
    have := tolPos N sample
    positivity

end Rectangles.Analysis.Line.Nodal
