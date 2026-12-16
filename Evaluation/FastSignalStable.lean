import FastSignalBudget

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open Panel (Tracked)
variable {a b : Digits.Code} {P H g B m n t u : ℕ}

/-- Absolute exponents for magnitude and for the loss of input precision, in bits. -/
structure Stable (P H n t : ℕ) (a : Digits.Code) (x : ℂ) : Prop where
  width : 5 ≤ P
  size : a.bound ≤ 2^n
  tracked : ∀ i, i+t ≤ H → Tracked i a x

theorem digitsLarge (hn : 2^32 ≤ N) : 5 ≤ precision N := by
  have h : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide : 1 < 2) _
  by_contra! h'
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : precision N ≤ 4)
  omega

namespace Stable

theorem relax (h : Stable P H n t a x) (hb : n ≤ m) (hg : t ≤ u) : Stable P H m u a x :=
  ⟨h.width,h.size.trans (Nat.pow_le_pow_right (by decide) hb),
    fun i hi => h.tracked _ (le_trans (Nat.add_le_add_left hg i) hi)⟩

theorem ofGood (hp : 5 ≤ P) (h : Good a x) (ha : a.bound ≤ 2^n) :
    Stable P H n 0 a x := ⟨hp,ha,fun i _ => Tracked.ofGood h i⟩

theorem num (hp : 5 ≤ P) (hj : j ≤ 2^n) : Stable P H n 0 (Digits.num j) (j:ℂ) :=
  ofGood hp (goodNum j) hj

theorem one (hp : 5 ≤ P) : Stable P H 0 0 (Digits.num 1) 1 := by
  simpa only [Nat.cast_one] using num (H := H) (n := 0) hp
    (by simp : 1 ≤ 2^0)

theorem common (h : Stable P H n t a x) (hn : n ≤ m) : a.bound ≤ 2^m :=
  (h.relax hn le_rfl).size

theorem plusBound (h : Stable P H n t a x) (k : Stable P H m u b y) :
    a.bound + b.bound ≤ 2^(max n m + 1) := by
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add (h.common (le_max_left _ _)) (k.common (le_max_right _ _))

theorem plus (h : Stable P H n t a x) (k : Stable P H m u b y) :
    Stable P H (max n m+1) (max t u+3) (Digits.add a b) (x+y) := by
  refine ⟨h.width,show a.bound + b.bound ≤ _ from h.plusBound k,?_⟩
  intro i hi
  exact (h.tracked (i+3) (by omega)).plus (k.tracked _ (by omega))

theorem minus (h : Stable P H n t a x) (k : Stable P H m u b y) :
    Stable P H (max n m+1) (max t u+3) (Digits.sub a b) (x-y) := by
  refine ⟨h.width,show a.bound + b.bound ≤ _ from h.plusBound k,?_⟩
  intro i hi
  exact (h.tracked (i+3) (by omega)).minus (k.tracked _ (by omega))

end Stable

end Rectangles.Analysis.Digits.Fast.Signal
