import IntegerPowers
import SeedEngine
import IntegerStorage
namespace Rectangles.Analysis.Seeds
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

-- Two arctangent loops and one or two chains of rounded squarings.
def setupJobs (H count : ℕ) := 2*(steps H+10) + count*(steps H+2)

theorem setupBound (H : ℕ) {n : ℕ} (h : n ≤ 2) :
    setupJobs H n ≤ 12*H+984 := by
  have hh := Nat.mul_le_mul_right (steps H+2) h
  unfold setupJobs steps at *
  omega

theorem arcSize {b k j : ℕ} (hb : 2 ≤ b) (hu : b ≤ 3) (hj : j ≤ k) :
    let a := arc b (2^(2*k)) j
    a.power ≤ 2^(4*k+2) ∧ a.power*(2*j+1) ≤ 2^(5*k+4) ∧
    |a.sign| = 1 ∧ |a.acc| ≤ (j:ℤ)*2^(2*k) := by
  have hd : 0 < 2^(2*k) := by positivity
  obtain ⟨hp,hs,hdiscard⟩ := arcInvariant b _ j hb hd
  have hpow : (arc b (2^(2*k)) j).power ≤ 2^(4*k+2) := by
    rw [hp]
    refine le_trans (Nat.pow_le_pow_left (show b ≤ 2^2 by omega) _) ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hpow,?_,by rw [hs,abs_pow,abs_neg,abs_one,one_pow],?_⟩
  · have h1 : 2*j+1 ≤ 2^(k+2) := by
      have := Nat.lt_two_pow_self (n:=k)
      rw [pow_add]; omega
    exact (Nat.mul_le_mul hpow h1).trans_eq (by rw [← pow_add]; congr 1; omega)
  · clear hp hs hpow hdiscard
    induction j with
    | zero => simp [arc]
    | succ j ih =>
      let a := arc b (2^(2*k)) j
      let r := 2^(2*k)/(a.power*(2*j+1))
      have hh : |a.sign| = 1 := by
        unfold a; rw [(arcInvariant b _ j hb hd).2.1,abs_pow,abs_neg,abs_one,one_pow]
      have hr : (r:ℤ) ≤ 2^(2*k) := by exact_mod_cast Nat.div_le_self (2^(2*k)) (a.power*(2*j+1))
      have e : (arc b (2^(2*k)) (j+1)).acc = a.acc+a.sign*r := by
        simp only [arc,Nat.fold_succ,a,r]
      rw [e,Nat.cast_succ,add_mul,one_mul]
      refine (abs_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
      rw [abs_mul,hh,one_mul,abs_of_nonneg (by positivity)]
      exact hr

theorem piSize (k : ℕ) : |piNum k| ≤ (2:ℤ)^(3*k+3) := by
  have a := (arcSize (b:=2) (by decide) (by decide) (le_refl k)).2.2.2
  have b := (arcSize (b:=3) (by decide) (by decide) (le_refl k)).2.2.2
  have h : (k:ℤ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le
  rw [piNum,abs_mul,abs_of_pos (by decide : (0:ℤ) < 4)]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a b)) (by decide : (0:ℤ) ≤ 4)).trans ?_
  rw [show 3*k+3=k+2*k+3 by omega,pow_add,pow_add]
  nlinarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (2:ℤ)^(2*k))]

noncomputable section
def boundedRun (H : ℕ) (axis : Bool) (c : ℤ) (d : ℕ) :=
  ∀ i ≤ steps H, fits (2*steps H+67)
    (iterate (2^(2*steps H)) (start H (common H) axis c d) i)

theorem runBound (H : ℕ) {axis : Bool} {c : ℤ} {d : ℕ} (hd : 0 < d) (hc : |c| ≤ 6*(d:ℤ))
    (hr : 0 ≤ (argument axis c d).re) : boundedRun H axis c d := by
  intro i hi
  have he := expIntermediate (H:=H) (value H axis c d) (angleBound axis hd hc) hr
    (initialError (steps H) axis hd hc) (oneSquare _ _ _ _) hi
  exact signedCap (B:=2*steps H) (c:=65) he (by omega)

theorem linearSize {c : ℤ} {k d R : ℕ} (hc : |c| ≤ 6*(d:ℤ)) (hd : d ≤ 2^R) :
    |piNum (k+10)*c*2^k| ≤ (2:ℤ)^(4*k+36+R) ∧
    2^(2*(k+10))*d ≤ 2^(2*k+20+R) := by
  have he : |c| ≤ 2^(R+3) := by
    have hu : (d:ℤ) ≤ 2^R := by exact_mod_cast hd
    rw [pow_add]; linarith
  constructor
  · rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℤ) < 2^k)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (piSize _) he (abs_nonneg _) (by positivity))
      (by positivity)).trans_eq (by rw [← pow_add,← pow_add]; congr 1; omega)
  · exact (Nat.mul_le_mul_left _ hd).trans_eq (by rw [← pow_add]; congr 1)

end
end Rectangles.Analysis.Seeds
