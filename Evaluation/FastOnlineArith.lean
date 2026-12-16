import FastAdaptiveLayout
import FastOnlineScan
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

variable {u v : VecZ} {x y : ℤ}

theorem prod (hx : x.natAbs ≤ n) (hy : y.natAbs ≤ m) : (x*y).natAbs ≤ n*m :=
  (Int.natAbs_mul _ _).le.trans (Nat.mul_le_mul hx hy)

theorem plus (hx : x.natAbs ≤ n) (hy : y.natAbs ≤ m) : (x+y).natAbs ≤ n+m :=
  (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)

theorem minus (hx : x.natAbs ≤ n) (hy : y.natAbs ≤ m) : (x-y).natAbs ≤ n+m :=
  (Int.natAbs_sub_le _ _).trans (Nat.add_le_add hx hy)

theorem near (hx : x.natAbs ≤ n) (hy : y.natAbs ≤ m) :
    (nearest x y).natAbs ≤ 2*n+m :=
  (Int.natAbs_ediv_le_natAbs _ _).trans
    (plus (prod (show (2:ℤ).natAbs ≤ 2 from le_rfl) hx) hy)

theorem ratioCap (hu : mag u ≤ n) (hv : mag v ≤ m) :
    let f := Series.ratioZ u v
    f.re.natAbs ≤ n*m+n*m ∧ f.im.natAbs ≤ n*m+n*m ∧ f.den.natAbs ≤ m*m+m*m := by
  simp only [Series.ratioZ,pow_two]
  exact ⟨plus (prod (left hu) (left hv)) (prod (right hu) (right hv)),
    minus (prod (right hu) (left hv)) (prod (left hu) (right hv)),
    plus (prod (left hv) (left hv)) (prod (right hv) (right hv))⟩

theorem snapBound (hu : mag u ≤ n) (hv : mag v ≤ n) :
    mag (Box.snap N u v) ≤ snapCap N n + snapCap N n := by
  have hh : ((2:ℤ)^Box.bits N).natAbs ≤ 2^Box.bits N := by rw [Int.natAbs_pow]; exact le_rfl
  have h := ratioCap hu hv
  unfold Box.snap
  dsimp only
  split
  · exact Nat.zero_le _
  · exact Nat.add_le_add (near (prod h.1 hh) h.2.2) (near (prod h.2.1 hh) h.2.2)

theorem phaseBound (hs : s < grid N) (hi : i ≤ n) (hx : x.natAbs ≤ m) :
    mag (Series.rawPhase N s (denominator N) i x) ≤ phaseCap N n m := by
  unfold mag phaseCap
  simp only [Series.rawPhase,Int.natAbs_neg]
  have hc : (2*(Nat.clog 2 (N+2):ℤ)+69).natAbs ≤ 2*Nat.clog 2 (N+2)+69 :=
    plus (prod (show (2:ℤ).natAbs ≤ 2 from le_rfl) (Int.natAbs_natCast _).le) le_rfl
  have hd := (Int.natAbs_natCast (denominator N)).le
  have hj : (i:ℤ).natAbs ≤ n := hi
  exact Nat.add_le_add (prod (prod hj hc) hd)
    (prod (prod (minus (prod (show (s:ℤ).natAbs ≤ grid N from hs.le) hj) (prod hx hd))
      (show (9:ℤ).natAbs ≤ 9 from le_rfl)) le_rfl)

theorem axisBound (hs : s < grid N) (hx : x.natAbs ≤ n) (hy : y.natAbs ≤ n) (hi : i ≤ n) :
    mag (Box.axis N s (denominator N) x y i) ≤ axisCap N n := by
  have hc : (2*(Nat.clog 2 (N+2):ℤ)+69).natAbs ≤ 2*Nat.clog 2 (N+2)+69 :=
    plus (prod (show (2:ℤ).natAbs ≤ 2 from le_rfl) (Int.natAbs_natCast _).le) le_rfl
  have hd := (Int.natAbs_natCast (denominator N)).le
  have hj : (i:ℤ).natAbs ≤ n := hi
  unfold axisCap phaseCap
  rw [Nat.add_mul]
  exact Nat.add_le_add (prod (prod (prod ((Int.natAbs_neg _).le.trans hx) hc) hd) hj)
    (prod (prod (prod (minus (prod (show (s:ℤ).natAbs ≤ grid N from hs.le) hx) (prod hy hd))
      (show (9:ℤ).natAbs ≤ 9 from le_rfl)) le_rfl) hj)

theorem totalMono {f g : ℕ → ℕ} (h : ∀ i < n, f i ≤ g i) :
    Regular.total f n ≤ Regular.total g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h n (by omega))

