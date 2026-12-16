import FastSignalStable

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Panel (Tracked)
variable {a b : Digits.Code} {P H g B m n t u : ℕ}

namespace Stable

theorem guard {A n : ℕ} (h : A ≤ 2^(n+1)) :
    extra (A+1) ≤ n+4 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  rw [pow_add]
  rw [pow_succ] at h
  have hn := Nat.one_le_pow n 2 (by decide)
  omega

theorem product (h : Stable P H n t a x) (k : Stable P H m u b y) :
    Stable P H (n+m) (max t u + (max n m + 4)) (Digits.mul a b) (x*y) := by
  refine ⟨h.width,?_,?_⟩
  · rw [pow_add]
    exact Nat.mul_le_mul h.size k.size
  intro i hi
  let L := i+extra (a.bound+b.bound+1)
  have he := guard (h.plusBound k)
  exact (h.tracked L (by unfold L; omega)).product
    (k.tracked _ (by unfold L; omega)) le_rfl

theorem inverse (h : Stable P H n t a x) (hx : x ≠ 0) (hx' : ‖x⁻¹‖ ≤ k)
    (hk : k ≤ 2^m) :
    Stable P H m (t+(m+m+4)) (Digits.inv k a) x⁻¹ := by
  refine ⟨h.width,hk,?_⟩
  intro i hi
  have hu : 2*k*k ≤ 2^(m+m+1) := by
    rw [pow_succ,pow_add,show 2*k*k = k*k*2 by ring]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)
  have hv := (Panel.extraMonotone (Nat.le_succ (2*k*k))).trans (guard hu)
  have ht := h.tracked (i+extra (2*k*k)) (by omega)
  have r := ht.good.inverse hx hx'
  refine ⟨r.bounded,?_⟩
  intro j hj
  simpa only [Digits.inv,Tracked.ideal,
    ite_eq_left (by omega : j+extra (2*k*k) ≤ i+extra (2*k*k))] using r.accurate j

end Stable

end Rectangles.Analysis.Digits.Fast.Signal
