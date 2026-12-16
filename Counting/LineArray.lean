import FastRegQuery
import LineRow
noncomputable section
namespace Rectangles.Analysis.Line
open Far Finset Polynomial
variable {N s : ℕ}


theorem scanSize {A : Type} (a : A) (f : ℕ → A → A) (n : ℕ) :
    (scan a f n).size = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [scan,Array.size_push,ih]

theorem scanEq {A : Type} (a : A) (f : ℕ → A → A) (g : ℕ → A)
    (h0 : g 0 = a) (hg : ∀ i, g (i+1) = f i (g i)) {n k : ℕ} (hk : k ≤ n) :
    (scan a f n).getD k a = g k := by
  induction n generalizing k with
  | zero => rw [show k = 0 by omega,h0]; rfl
  | succ n ih =>
    rw [scan,Array.getD_eq_getD_getElem?,Array.getElem?_push,scanSize]
    split
    · rename_i h
      rw [h,hg,ih (le_refl n)]
      rfl
    · rw [← Array.getD_eq_getD_getElem?]
      exact ih (by omega)

def column (K : ℕ) (v : Fin 94 → ℂ) (d : ℕ) (p : Bool) :=
  scan (0:ℂ[X]) (fun i a => a + (if p then ((i+1:ℕ):ℂ) else 1) • item v d (i+1)) K

theorem columnEq {K n : ℕ} (hn : n ≤ K) (v : Fin 94 → ℂ) (d : ℕ) (p : Bool) :
    (column K v d p).getD n 0 = tab v d p n :=
  scanEq (0:ℂ[X]) (fun i a => a + (if p then ((i+1:ℕ):ℂ) else 1) • item v d (i+1)) (tab v d p) rfl (fun _ => rfl) hn

def rad (N : ℕ) := 2^((precision N+9)/10)
def widthA (N : ℕ) := 514*rad N + 1
def addr (N : ℕ) (i : ℤ) := (i+257*(rad N:ℤ)).toNat
def decode (N i : ℕ) := (i:ℤ) - 257*(rad N:ℤ)
def lattice (N a i j : ℕ) : ℂ :=
  let h := mesh ((2:ℝ)^a) (growthR N)
  ⟨(decode N i:ℝ)*h,(decode N j:ℝ)*h⟩
def cube (N d : ℕ) (p : Bool) :=
  Array.ofFn fun a : Fin (precision N+1) =>
    Array.ofFn fun i : Fin (widthA N) =>
      Array.ofFn fun j : Fin (widthA N) =>
        column N.sqrt (nodes (2^a.val) (growthR N) (lattice N a i j)) d p

def get (N d : ℕ) (p : Bool) (z : ℂ) (n : ℕ) :=
  let a := Nat.log 2 ⌊pivot z⌋₊
  let i := addr N (code (scale z) (rad N) z.re)
  let j := addr N (code (scale z) (rad N) z.im)
  ((((cube N d p).getD a #[]).getD i #[]).getD j #[]).getD n 0

theorem addressEq {i : ℤ} (h : i ∈ keys (rad N)) :
    addr N i < widthA N ∧ decode N (addr N i) = i := by
  rw [keys,mem_Icc] at h
  unfold addr widthA decode
  omega

theorem radEq (N : ℕ) : (rad N:ℝ) = growthR N := by simp [rad,growthR]

theorem getEq {z : ℂ} {n : ℕ} (hz : pivot z ≤ N) (hn : n ≤ N.sqrt) (d : ℕ) (p : Bool) :
    get N d p z n = tab (nodes (scale z) (growthR N) (center (scale z) (growthR N) z)) d p n := by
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
  rw [← Array.getD_eq_getD_getElem?,columnEq hn]
  simp only [lattice,h2,h4]
  simp only [center,snap,code,radEq,scale]

def lengthSum (N d : ℕ) (z c e : ℂ) (n : ℕ) :=
  c * (get N d false z n).eval z + e * (get N d true z n).eval z

theorem lengthEq {z : ℂ} {n : ℕ} (hz : pivot z ≤ N) (hn : n ≤ N.sqrt) (d : ℕ) (c e : ℂ) :
    lengthSum N d z c e n = read (scale z) (growthR N) z c e d n := by
  rw [lengthSum,getEq hz hn,getEq hz hn]; rfl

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

theorem arrayLineEq (hN : 2 ≤ N) {r : Row} (h : good N s r) (d : ℕ) (c e : ℂ) :
    arrayLine N d (α N s r) (β N s r) c e r.last =
    lineRead (growthR N) (α N s r) (β N s r) c e d r.last := by
  obtain ⟨hz,hn,hl⟩ := shiftBound hN h
  unfold arrayLine
  dsimp only
  rw [lengthEq hn ((show pick (α N s r) (β N s r) r.last ≤ r.last from min_le_left _ _).trans hl),lengthEq hz ((Nat.sub_le _ _).trans hl)]
  rfl

def powersTable (N : ℕ) := Array.ofFn fun j : Fin 95 =>
  scan (0:ℂ) (fun i a => a + (i:ℂ)^j.val) (N.sqrt+1)
def arrayReg (N : ℕ) (w : Bool) (a b c e : ℂ) (n : ℕ) :=
  ∑ j ∈ range 95, (rowPoly w (growthR N) a b c e).coeff j *
    ((powersTable N).getD j #[]).getD (n+1) 0

theorem arrayRegEq (w : Bool) (a b c e : ℂ) {n : ℕ} (hn : n ≤ N.sqrt) :
    arrayReg N w a b c e n = regRead w (growthR N) a b c e n := by
  apply sum_congr rfl
  intro j hj
  rw [powersTable,Array.getD_eq_getD_getElem? (i := j),Array.getElem?_ofFn,dite_eq_left (mem_range.mp hj)]
  congr 1
  exact scanEq (0:ℂ) (fun i a => a+(i:ℂ)^j) (powers j) rfl (fun _ => rfl) (Nat.succ_le_succ hn)

def arrayRow (N s : ℕ) (w p : Bool) (r : Row) :=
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
  rw [arrayLineEq hN h,arrayLineEq hN h,arrayRegEq _ _ _ _ _ (shiftBound hN h).2.2]
  rfl

def slots (N : ℕ) :=
  4*(precision N+1)*(widthA N)^2*(N.sqrt+1) + 95*(N.sqrt+2)
theorem slotBound (N : ℕ) :
    slots N ≤ 4*(precision N+1)*515^2*(rad N)^2*(N.sqrt+1) + 95*(N.sqrt+2) := by
  have hr : 1 ≤ rad N := Nat.one_le_pow _ _ (by decide)
  have he : widthA N ≤ 515*rad N := by unfold widthA; omega
  unfold slots
  rw [mul_assoc (4*(precision N+1)) (515^2),← mul_pow]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left he 2))) _
open Safe
open scoped Classical
def evaluateRows (N s : ℕ) (w p : Bool) : List Row → Finset ℕ → ℂ
  | [], S => ∑ b ∈ S, targetRow N s w p b
  | r::rs, S =>
    if good N s r ∧ support r ⊆ S then
      arrayRow N s w p r + evaluateRows N s w p rs (S \ support r)
    else evaluateRows N s w p rs S

theorem rowsBound (hN : 2 ≤ N) (s : ℕ) (w p : Bool) (rs : List Row) (S : Finset ℕ) :
    ‖evaluateRows N s w p rs S - ∑ b ∈ S, targetRow N s w p b‖ ≤
      S.card * (tolerance N s / N.sqrt) := by
  induction rs generalizing S with
  | nil =>
    have := tolPos N s
    simp [evaluateRows]; positivity
  | cons r rs ih =>
    rw [evaluateRows]
    split
    · rename_i h
      rw [arrayRowEq hN h.1]
      have hh := norm_add_le_of_le (rowBound hN w p h.1) (ih (S \ support r))
      rw [← add_sub_add_comm,add_comm (∑ b ∈ support r, targetRow N s w p b),
        sum_sdiff h.2,← add_mul,add_comm ((support r).card:ℝ),← Nat.cast_add,card_sdiff_add_card_eq_card h.2] at hh
      exact hh
    · exact ih S
#print axioms rowsBound
end Rectangles.Analysis.Line
