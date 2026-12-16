import RoundBasic
import IntegerResult
namespace Rectangles.Analysis.Line.ZTransform
open Fixed
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

-- One rounded complex multiplication per step at B+g fractional bits.
-- Only the exported table is rounded to B bits.
def advance (D G : ℤ) (z : VecZ) (s : VecZ × Array VecZ) :=
  (shrink D (times s.1 z),s.2.push (shrink G s.1))

def progression (n B g : ℕ) (v z : VecZ) :=
  let D := (2:ℤ)^(B+g)
  let G := (2:ℤ)^g
  n.fold (fun _ _ => advance D G z) (v,#[])

def term (i H : ℕ) (v z : VecZ) :=
  let D := (2:ℤ)^H
  i.fold (fun _ _ a => shrink D (times a z)) v

theorem progressionSpec (n B g : ℕ) (v z : VecZ) :
    let s := progression n B g v z
    s.1 = term n (B+g) v z ∧ s.2.size = n ∧
    ∀ i < n, load s.2 i = shrink (2^g) (term i (B+g) v z) := by
  induction n with
  | zero => exact ⟨rfl,rfl,by omega⟩
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    have e : progression (n+1) B g v z =
        advance (2^(B+g)) (2^g) z (progression n B g v z) := by
      simp only [progression,Nat.fold_succ]
    have f : term (n+1) (B+g) v z =
        shrink (2^(B+g)) (times (term n (B+g) v z) z) := by
      simp only [term,Nat.fold_succ]
    simp only [e,f,advance,a,Array.size_push,b,true_and]
    intro i hi
    rw [load,Array.getD_eq_getD_getElem?,Array.getElem?_push,b]
    by_cases h : i = n
    · simp [h]
    · rw [ite_eq_right h,← Array.getD_eq_getD_getElem?]; exact c i (by omega)

noncomputable section
variable {B g i H : ℕ} {a z : ℂ} {v r : VecZ}

theorem drift (hv : unpack H v = a) (ha : ‖a‖ ≤ 1) (hz : 1 ≤ ‖z‖)
    (hr : ‖unpack H r - z‖ ≤ stepSize H) (h : 3*i*stepSize H ≤ 1) :
    ‖unpack H (term i H v r) - a*z^i‖ ≤ 3*i*stepSize H*‖z‖^i := by
  have hd : 0 ≤ stepSize H := by unfold stepSize; positivity
  induction i with
  | zero => simp [term,hv]
  | succ i ih =>
    push_cast at h ⊢
    have hj : 3*i*stepSize H ≤ 1 := by linarith
    have he := ih hj
    let x := unpack H (term i H v r)
    have hx : ‖x‖ ≤ 2*‖z‖^i := by
      have hb := norm_add_le (x-a*z^i) (a*z^i)
      rw [sub_add_cancel,norm_mul,norm_pow] at hb
      exact hb.trans ((add_le_add (he.trans (mul_le_of_le_one_left (by positivity) hj))
        (mul_le_of_le_one_left (by positivity) ha)).trans_eq (two_mul _).symm)
    have hr' : ‖x * (unpack H r-z)‖ ≤ 2*‖z‖^i * stepSize H := by
      rw [norm_mul]; exact mul_le_mul hx hr (norm_nonneg _) (by positivity)
    have hy : ‖(x-a*z^i)*z‖ ≤ 3*i*stepSize H*‖z‖^(i+1) := by
      rw [norm_mul,pow_succ,← mul_assoc]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
    have ee : term (i+1) H v r = shrink (2^H) (times (term i H v r) r) := by
      simp only [term,Nat.fold_succ]
    rw [ee,shrinkEq H H,timesEq]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (x*unpack H r) _).trans ?_
    rw [show x*unpack H r-a*z^(i+1) = x*(unpack H r-z)+(x-a*z^i)*z by rw [pow_succ]; ring]
    refine (add_le_add (encodeBound _ _) (norm_add_le_of_le hr' hy)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := i+1) hz) hd
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (show i ≤ i+1 by omega)) hd
    linarith only [h1,h2]

theorem exportBound {d e : ℕ}
    (hv : unpack (B+g) v = a) (ha : ‖a‖ ≤ 1) (hz : 1 ≤ ‖z‖)
    (hr : ‖unpack (B+g) r - z‖ ≤ stepSize (B+g)) (hg : g = d+e+4)
    (hi : i ≤ 2^d) (he : ‖z‖^i ≤ 2^e) :
    ‖unpack B (shrink (2^g) (term i (B+g) v r)) - a*z^i‖ ≤ stepSize B := by
  have hd : 0 ≤ stepSize (B+g) := by unfold stepSize; positivity
  have hb : 3*i*stepSize (B+g)*‖z‖^i ≤ (3/16)*stepSize B := by
    calc
      _ ≤ 3*(2:ℝ)^d*stepSize (B+g)*2^e := by
        have h : (i:ℝ) ≤ 2^d := by exact_mod_cast hi
        gcongr
      _ = _ := by rw [hg,stepSize,stepSize,pow_add,pow_add,pow_add]; field_simp; ring
  have h0 : 3*i*stepSize (B+g) ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (n:=i) hz)).trans
      (hb.trans (by linarith [stepSmall B]))
  rw [shrinkEq B g]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (unpack (B+g) (term i (B+g) v r)) _).trans ?_
  refine (add_le_add (quantTight B _) ((drift hv ha hz hr h0).trans hb)).trans ?_
  linarith [show 0 ≤ stepSize B by unfold stepSize; positivity]

end
end Rectangles.Analysis.Line.ZTransform
