import FastPanelTracked

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {a b : Digits.Code} {B H : ℕ}

namespace Tracked

theorem product (h : Tracked H a x) (g : Tracked H b y)
    (ht : B+extra (a.bound+b.bound+1) ≤ H) :
    Tracked B (Digits.mul a b) (x*y) := by
  have t := h.good.product g.good
  refine ⟨t.bounded,?_⟩
  intro i hi
  simpa only [Digits.mul,ideal,ite_eq_left (by omega : i+extra (a.bound+b.bound+1) ≤ H)]
    using t.accurate i

theorem powerBound (a : Digits.Code) (n : ℕ) : (Digits.power a n).bound = 1 := by
  cases n <;> rfl

theorem pow (h : Tracked H a x) (ha : a.bound = 1) (hx : ‖x‖ ≤ 1) (ht : B+4*j ≤ H) :
    Tracked B (Digits.power a j) (x^j) := by
  induction j generalizing B with
  | zero => simpa [Digits.power] using ofGood (goodNum 1) B
  | succ j ih =>
    have e : extra (1+1+1) = 4 := Nat.clog_pow 2 4 (by decide)
    have t : B+4 ≤ H := by omega
    have r := (ih (B := B+4) (by omega)).product (h.down t)
      (B := B) (by rw [powerBound,ha,e])
    rw [Digits.power,pow_succ]
    exact r.cap (by rw [← pow_succ,norm_pow,Nat.cast_one]; exact pow_le_one₀ (norm_nonneg _) hx)

end Tracked

end Rectangles.Analysis.Digits.Fast.Panel
