import FastSignalIntervals

namespace Rectangles.Analysis.Digits.Fast.Signal
open Line Line.Fixed Safe Finset Far
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

abbrev Pairing (α : Type) := Bool → Bool → α

noncomputable def blend (K j : ℕ) (u v : ℂ) (w : Bool) (X Y : Pairing ℂ) :=
  if w then v * ((j:ℂ)*X false false - K*X false true) +
    u * ((j:ℂ)*Y true false - 2*K*Y true true - j*X true false + K*X true true)
  else u * (X false false - (rightSet K j).card - Y false false)

theorem blendError {E : ℝ} (he : 0 ≤ E) (K j : ℕ) (u v : ℂ) (w : Bool)
    {X Y X' Y' : Pairing ℂ}
    (hx : ∀ a b, ‖X a b - X' a b‖ ≤ E) (hy : ∀ a b, ‖Y a b - Y' a b‖ ≤ E) :
    ‖blend K j u v w X Y - blend K j u v w X' Y'‖ ≤ gain K j u v * E := by
  have sm {x y : ℂ} {e : ℝ} (z : ℂ) (h : ‖x-y‖ ≤ e) :
      ‖z*x-z*y‖ ≤ ‖z‖*e := by rw [← mul_sub,norm_mul]; gcongr
  have sub {a b c d : ℂ} {e f : ℝ} (h : ‖a-b‖ ≤ e) (g : ‖c-d‖ ≤ f) :
      ‖a-c-(b-d)‖ ≤ e+f := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add h g)
  have plus {a b c d : ℂ} {e f : ℝ} (h : ‖a-b‖ ≤ e) (g : ‖c-d‖ ≤ f) :
      ‖a+c-(b+d)‖ ≤ e+f := by
    rw [add_sub_add_comm]
    exact norm_add_le_of_le h g
  unfold gain
  cases w
  · have hh := hx false false
    have hh' : ‖X false false - ((rightSet K j).card:ℂ) - (X' false false - ((rightSet K j).card:ℂ))‖ ≤ E := by simpa using hh
    refine (sm u (sub hh' (hy false false))).trans ?_
    have h : (0:ℝ) ≤ (‖v‖*(j+K:ℝ) + ‖u‖*(2*j+3*K:ℝ))*E := by positivity
    linarith only [h]
  · refine (plus (sm v (sub (sm j (hx false false)) (sm K (hx false true))))
      (sm u (plus (sub (sub (sm j (hy true false)) (sm (2*K) (hy true true))) (sm j (hx true false))) (sm K (hx true true))))).trans ?_
    simp only [norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    linarith only [mul_nonneg (norm_nonneg u) he]



noncomputable def exactLeft (N s j : ℕ) : Pairing ℂ :=
  fun w p => Safe.left (balanced N) N.sqrt j (targetRow N s w p)

noncomputable def exactRight (N s j : ℕ) : Pairing ℂ :=
  fun w p => Safe.right (balanced N) N.sqrt j (targetRow N s w p)

theorem blendExact (N s j : ℕ) (w : Bool) :
    blend N.sqrt j (dVal N (safePoint N s) j) (dDot N (safePoint N s) j) w
      (exactLeft N s j) (exactRight N s j) =
      treeQuery (balanced N) N w (safePoint N s) j := by
  have row (a b : Bool) : targetRow N s a b = fun i : ℕ =>
      (if b then (i:ℂ)/N.sqrt else 1) *
        (if a then moment (safePoint N s ^ i) else geom (safePoint N s ^ i)) := rfl
  simp only [blend,treeQuery,exactLeft,exactRight,row,ite_true,
    Bool.false_eq_true,ite_false,one_mul]

end Rectangles.Analysis.Digits.Fast.Signal
