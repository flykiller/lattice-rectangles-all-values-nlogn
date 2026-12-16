import Certified
namespace Rectangles.Analysis.Division
set_option maxHeartbeats 500000

-- (numerator, denominator) approximates 1 / D. The initial division
-- by H is a lookup. All later denominators are powers of two.
def advance (D : ℤ) (p : ℤ × ℤ) :=
  (p.1*(2*p.2-D*p.1),p.2^2)

def run (D : ℤ) (p : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => p
  | k+1 => advance D (run D p k)

def index (U V D : ℤ) := U*D / V
def seed (U V D : ℤ) := (U^2 / index U V D,U*V)
def residual (D : ℤ) (p : ℤ × ℤ) := p.2-D*p.1
def correct (A D q : ℤ) :=
  let r := A-q*D
  if r < D then (q,r) else (q+1,r-D)
def divide (U V D A : ℤ) (k : ℕ) :=
  let p := run D (seed U V D) k
  correct A D (A*p.1/p.2)

variable {D A V U H : ℤ} {p : ℤ × ℤ} {k : ℕ}

theorem slot (hu : 0 < U) (hv : 0 < V) (hl : V ≤ D) (hh : D < 2*V) :
    U ≤ index U V D ∧ index U V D < 2*U := by
  unfold index
  rw [Int.le_ediv_iff_mul_le hv,Int.ediv_lt_iff_lt_mul hv]
  constructor <;> nlinarith

theorem seedBound (hu : 0 < U) (hv : 0 < V) (hl : V ≤ D) (hh : D < 2*V) :
    |residual D (seed U V D)| ≤ 2*V := by
  let h := index U V D
  let t := U^2/h
  have hh' : U ≤ h := (slot hu hv hl hh).1
  have hp : 0 < h := by linarith
  have hi : h*V ≤ U*D := Int.ediv_mul_le _ hv.ne'
  have hj : U*D < h*V+V := by simpa [add_mul,h,index] using Int.lt_ediv_add_one_mul_self (U*D) hv
  have ht : t*h ≤ U^2 := Int.ediv_mul_le _ hp.ne'
  have hs : U^2 < t*h+h := by simpa [add_mul,t] using Int.lt_ediv_add_one_mul_self (U^2) hp
  have hu' : 0 ≤ t := Int.ediv_nonneg (sq_nonneg _) hp.le
  have hc : t ≤ U := le_of_mul_le_mul_right (ht.trans (by nlinarith : U^2 ≤ U*h)) hp
  change |U*V-D*t| ≤ 2*V
  rw [abs_le]
  constructor <;> apply le_of_mul_le_mul_right _ hu
  · linarith only [mul_le_mul_of_nonneg_right ht hv.le,mul_le_mul_of_nonneg_right hj.le hu',
      mul_le_mul_of_nonneg_right hc hv.le,mul_pos hu hv]
  · linarith only [mul_le_mul_of_nonneg_right hs.le hv.le,mul_le_mul_of_nonneg_right hi hu',
      mul_le_mul_of_nonneg_left hh.le hu.le,hi]

theorem squareStep (D : ℤ) (p : ℤ × ℤ) : residual D (advance D p) = (residual D p)^2 := by
  simp only [residual,advance]; ring

theorem iteration (D : ℤ) (p : ℤ × ℤ) (k : ℕ) :
    residual D (run D p k) = (residual D p)^(2^k) ∧
    (run D p k).2 = p.2^(2^k) := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [run,squareStep,ih.1,pow_succ (2:ℕ),pow_mul,pow_mul]
    exact ⟨rfl,congrArg (fun x : ℤ => x^2) ih.2⟩

theorem finish (hD : 0 < D) (hp : 0 < p.2) (ha : 0 ≤ A)
    (h0 : 0 ≤ residual D p) (h1 : A*residual D p < p.2) :
    correct A D (A*p.1/p.2) = (A/D,A%D) := by
  let q := A*p.1/p.2
  have hx : q*p.2 ≤ A*p.1 := Int.ediv_mul_le _ hp.ne'
  have hy : A*p.1 < q*p.2+p.2 := by simpa [add_mul,q] using Int.lt_ediv_add_one_mul_self (A*p.1) hp
  unfold residual at *
  have hl : q*D ≤ A := by
    apply le_of_mul_le_mul_right _ hp
    linarith only [mul_le_mul_of_nonneg_right hx hD.le,mul_nonneg ha h0]
  have hr : A < (q+2)*D := by
    apply lt_of_mul_lt_mul_right _ hp.le
    linarith only [h1,mul_lt_mul_of_pos_right hy hD,
      mul_le_mul_of_nonneg_right (show 1 ≤ D by omega) hp.le]
  have step (x : ℤ) (l : x*D ≤ A) (r : A < x*D + D) :
      (x,A-x*D) = (A/D,A%D) := by
    have h : A/D = x := le_antisymm (by
      have ht := (Int.ediv_lt_iff_lt_mul hD).mpr (by linarith : A < (x+1)*D)
      omega) ((Int.le_ediv_iff_mul_le hD).mpr l)
    rw [Int.emod_def,h,mul_comm D]
  change correct A D q = _
  unfold correct
  dsimp only
  split
  · exact step q hl (by linarith)
  · rw [show A-q*D-D = A-(q+1)*D by ring]
    exact step _ (by linarith) (by linarith)

theorem divideBound (hU : 0 < U) (hv : 0 < V) (hl : V ≤ D) (hh : D < 2*V)
    (ha : 0 ≤ A) (hk : 0 < k) (hc : A * 2^(2^k) < U^(2^k)) :
    divide U V D A k = (A/D,A%D) := by
  let s := seed U V D
  have hd : 0 < D := hv.trans_le hl
  have hp : 0 < s.2 := mul_pos hU hv
  obtain ⟨he,hf⟩ := iteration D s k
  have h0 : 0 ≤ residual D (run D s k) := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [run,squareStep]
    exact sq_nonneg _
  apply finish hd (by rw [hf]; positivity) ha h0
  rw [hf,← abs_of_nonneg h0,he,abs_pow]
  have hb : |residual D s| ≤ 2*V := seedBound hU hv hl hh
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb _) ha) ?_
  change A * (2*V)^(2^k) < (U*V)^(2^k)
  rw [mul_pow,mul_pow,← mul_assoc]
  exact mul_lt_mul_of_pos_right hc (by positivity)

theorem divideCorrect {P c : ℕ} (hP : 12 ≤ P) (hk : 0 < k) (hc : 8*c ≤ 2^k)
    (hv : 0 < V) (hl : V ≤ D) (hh : D < 2*V) (ha : 0 ≤ A) (hA : A < 2^(c*P)) :
    divide (2^(P/4)) V D A k = (A/D,A%D) := by
  have h : c*P + 2^k ≤ P/4 * 2^k := by
    have hh' : P ≤ 8*(P/4-1) := by omega
    have hx := Nat.mul_le_mul hh' hc
    have he : c*P ≤ (P/4-1)*2^k := by nlinarith only [hx]
    conv_rhs => lhs; rw [show P/4 = P/4-1+1 by omega]
    rw [add_mul,one_mul]
    omega
  apply divideBound (by positivity) hv hl hh ha hk
  refine (mul_lt_mul_of_pos_right hA (by positivity : 0 < (2:ℤ)^(2^k))).trans_le ?_
  rw [← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by decide) h

theorem dyadicDenominator (s t k : ℕ) (D : ℤ) :
    (run D (seed (2^s) (2^t) D) k).2 = 2^((s+t)*2^k) := by
  rw [(iteration _ _ _).2]
  simp only [seed,pow_mul,pow_add]

end Rectangles.Analysis.Division
