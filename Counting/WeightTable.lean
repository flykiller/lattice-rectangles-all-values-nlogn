import WeightKernel

namespace Rectangles.Analysis.WindowDigits
open Window Polynomial
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
abbrev Table := Array (Array (Array ℤ))

def get (A : Table) (i j : Fin 2) (k : ℕ) := ((A.getD i.val #[]).getD j.val #[]).getD k 0

def tab (K : ℕ) (f : Fin 2 → Fin 2 → ℕ → ℤ) : Table :=
  Array.ofFn fun i : Fin 2 => Array.ofFn fun j : Fin 2 =>
    Array.ofFn fun k : Fin K => f i j k.val

def next (K : ℕ) (D u : ℤ) (A : Table) := tab K fun i j k =>
  if i = 0 then blend D u (get A 0 j k) (get A 1 j k)
  else if k = 0 then 0 else blend D u (get A 1 j (k-1)) (get A 0 j (k-1))

def power (K : ℕ) (D u : ℤ) : ℕ → Table
  | 0 => tab K fun i j k => if i = j ∧ k = 0 then D else 0
  | m+1 => next K D u (power K D u m)

theorem readTab {K k : ℕ} (hk : k < K) (f : Fin 2 → Fin 2 → ℕ → ℤ) (i j : Fin 2) :
    get (tab K f) i j k = f i j k := by
  simp [get,tab,Array.getD_eq_getD_getElem?,i.isLt,j.isLt,hk]

noncomputable section
variable {K k : ℕ} {D u : ℤ} {t : ℝ}

def entry (t : ℝ) (m : ℕ) (i j : Fin 2) (k : ℕ) :=
  ((B t ^ m) i j).coeff k / (1+t)^m

theorem entryZero (t : ℝ) (i j : Fin 2) (k : ℕ) :
    entry t 0 i j k = if i = j ∧ k = 0 then 1 else 0 := by
  by_cases h : i = j <;> cases k <;> simp [h,entry,coeff_one]

theorem entryNext (t : ℝ) (m : ℕ) (i j : Fin 2) (k : ℕ) :
    entry t (m+1) i j k =
    if i = 0 then mix t (entry t m 0 j k) (entry t m 1 j k)
    else if k = 0 then 0 else mix t (entry t m 1 j (k-1)) (entry t m 0 j (k-1)) := by
  have b00 : B t 0 0 = 1 := rfl
  have b01 : B t 0 1 = C t := rfl
  have b10 : B t 1 0 = Polynomial.X*C t := rfl
  have b11 : B t 1 1 = Polynomial.X := rfl
  rw [entry,pow_succ',Matrix.mul_apply,Fin.sum_univ_two]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · simp only [b00,b01,one_mul,coeff_add,coeff_C_mul,ite_true,entry,mix,
      pow_succ,div_eq_mul_inv,mul_inv]
    ring
  · cases k with
    | zero => simp [B,mul_assoc]
    | succ k =>
      simp only [b10,b11,mul_assoc,coeff_add,coeff_X_mul,coeff_C_mul,
        one_ne_zero,ite_false,Nat.succ_ne_zero,Nat.succ_sub_one,entry,mix,pow_succ]
      simp only [div_eq_mul_inv,mul_inv]
      ring

def good (D : ℤ) (m : ℕ) (v : ℤ) (x : ℝ) :=
  v ∈ Set.Icc (0:ℤ) D ∧ x ∈ Set.Icc (0:ℝ) 1 ∧ |(v:ℝ)-D*x| ≤ 2*m

theorem goodMix {m : ℕ} {a b : ℤ} {x y : ℝ} (hd : 0 < D) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hs : |(u:ℝ)-D*t| ≤ 1) (ha : good D m a x) (hb : good D m b y) :
    good D (m+1) (blend D u a b) (mix t x y) := by
  refine ⟨blendRange hd hu ha.1 hb.1,mixRange ht ha.2.1 hb.2.1,?_⟩
  exact (blendError hd hu ht hs ha.2.1 hb.2.1 ha.2.2 hb.2.2).trans_eq (by push_cast; ring)

theorem powerGood (hd : 0 < D) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hs : |(u:ℝ)-D*t| ≤ 1) (m : ℕ) (i j : Fin 2) (hk : k < K) :
    good D m (get (power K D u m) i j k) (entry t m i j k) := by
  induction m generalizing i k with
  | zero =>
    rw [power,readTab hk,entryZero]
    split <;> simp [good,hd.le]
  | succ m ih =>
    rw [power,next,readTab hk,entryNext]
    split
    · exact goodMix hd hu ht hs (ih _ hk) (ih _ hk)
    · split
      · simp [good,hd.le]; positivity
      · exact goodMix hd hu ht hs (ih _ (by omega)) (ih _ (by omega))

end
end Rectangles.Analysis.WindowDigits
