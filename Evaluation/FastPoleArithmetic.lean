import FastPoleCore
import FastFractionBounds

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Finset

namespace Tensor
variable {u v i j : ℕ}

-- All estimates refer to the actual arguments of executeAll and pass.
def Cap (u i : ℕ) := u ≤ 2^i

theorem Cap.enlarge (h : Cap u i) (hi : i ≤ j) : Cap u j :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) hi)

theorem Cap.plus (hu : Cap u i) (hv : Cap v j) : Cap (u+v) (max i j + 1) := by
  have ha := hu.enlarge (le_max_left i j)
  have hb := hv.enlarge (le_max_right i j)
  unfold Cap at *
  rw [pow_succ]; omega

theorem Cap.times (hu : Cap u i) (hv : Cap v j) : Cap (u*v) (i+j) := by
  unfold Cap at *
  rw [pow_add]
  exact Nat.mul_le_mul hu hv

end Tensor
open Tensor (Cap)

namespace CyclicRow.Width
theorem powSmall (e : ℕ) : Small e (2^e) := le_of_eq (abs_of_pos (by positivity))

def VectorFits (e : ℕ) (s : VecZ) := Small e s.1 ∧ Small e s.2

theorem radiusCap (N : ℕ) : Cap (Short.radius N) (precision N) := by
  unfold Cap Short.radius precision
  exact Nat.pow_le_pow_right (by decide) (by omega)

end CyclicRow.Width

namespace TransferWidth
open CyclicRow.Width (VectorFits)
open Transfer
variable {b c e f n : ℕ}

def Vec (b : ℕ) (x : VecZ) := |x.1| ≤ b ∧ |x.2| ≤ (b:ℤ)
variable {x y : VecZ}

theorem Vec.up (hx : Vec b x) (hb : b ≤ c) : Vec c x :=
  ⟨le_trans hx.1 (by exact_mod_cast hb), le_trans hx.2 (by exact_mod_cast hb)⟩
theorem Vec.add (hx : Vec b x) (hy : Vec c y) : Vec (b+c) (x+y) := by
  simp only [Vec,Prod.fst_add,Prod.snd_add,Nat.cast_add]
  exact ⟨(abs_add_le ..).trans (add_le_add hx.1 hy.1),
    (abs_add_le ..).trans (add_le_add hx.2 hy.2)⟩
theorem zeroV (b : ℕ) : Vec b 0 := by simp [Vec]
theorem Vec.bits (hx : Vec b x) (hb : Cap b e) : VectorFits e x :=
  ⟨le_trans hx.1 (by unfold Cap at hb; exact_mod_cast hb),
   le_trans hx.2 (by unfold Cap at hb; exact_mod_cast hb)⟩
theorem ofBits (hx : VectorFits e x) : Vec (2^e) x := by
  simpa only [Vec,VectorFits,CyclicRow.Width.Small,Nat.cast_pow,Nat.cast_ofNat] using hx
theorem widen (hx : VectorFits e x) (h : e ≤ f) : VectorFits f x :=
  ⟨hx.1.up h,hx.2.up h⟩
theorem scale (hx : VectorFits e x) {z : ℤ} (hz : Scalar f z) :
    VectorFits (e+f) (scaled x z) := ⟨hx.1.prod hz,hx.2.prod hz⟩
theorem vectorSum {α : Type} (S : Finset α) (g : α → VecZ) (h : ∀ i, VectorFits e (g i))
    (hs : Cap S.card f) : VectorFits (f+e) (∑ i ∈ S, g i) := by
  have hh (T : Finset α) : Vec (T.card*2^e) (∑ i ∈ T, g i) := by
    classical
    induction T using Finset.induction_on with
    | empty => rw [sum_empty]; exact zeroV _
    | @insert a T ha ih =>
      rw [sum_insert ha,card_insert_of_notMem ha,add_mul,one_mul,add_comm]
      exact (ofBits (h a)).add ih
  exact (hh S).bits (hs.times (le_refl _ : Cap (2^e) e))

theorem power {x : ℤ} (h : Scalar e x) (k : ℕ) : Scalar (e*k) (x^k) := by
  rw [Scalar,CyclicRow.Width.Small,abs_pow,pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) h k

theorem smallNat (h : Cap n e) : Scalar e (n:ℤ) := by
  rw [Scalar,CyclicRow.Width.Small,abs_of_nonneg (by positivity)]
  unfold Cap at h
  exact_mod_cast h
theorem one (e : ℕ) : Scalar e 1 := one_le_pow₀ (by decide)
theorem zero (e : ℕ) : Scalar e 0 := by rw [Scalar,CyclicRow.Width.Small,abs_zero]; positivity

end TransferWidth
end Rectangles.Analysis.Digits.Fast
