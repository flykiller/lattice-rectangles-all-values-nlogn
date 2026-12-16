import FastEvalAddress
namespace Rectangles.Analysis.Digits.Fast.NodeEval
open Line Line.Fixed Safe Far Level Transfer Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k : ℕ} {w p : Bool}


open Direct
def rounded (b : ℕ) (f : Fraction) : VecZ :=
  let v := Direct.positive f
  (nearest (v.re*2^b) v.den,nearest (v.im*2^b) v.den)

theorem roundedBound (b : ℕ) (f : Fraction) :
    ‖unpack b (rounded b f) - Series.val f‖ ≤ 3/4 * stepSize b := by
  obtain ⟨hp,he⟩ := Direct.normalize f
  have hh : unpack b (rounded b f) = quant b (Series.val (Direct.positive f)) := by
    simp only [rounded,nearestEq _ _ hp,unpack,quant,quantReal,Series.val,
      Int.cast_mul,Int.cast_pow,Int.cast_ofNat,div_mul_eq_mul_div]
  rw [hh,he]
  exact Line.ZTransform.quantTight _ _

theorem finishBound {x : ℂ} {f : Fraction}
    (h : ‖Series.val f - x‖ ≤ 26*stepSize (b+7)) :
    ‖unpack b (rounded b f) - x‖ ≤ stepSize b := by
  have he : stepSize (b+7) = stepSize b/128 := by
    unfold stepSize
    rw [pow_add,mul_inv]
    norm_num
    ring
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (roundedBound b f) h).trans ?_)
  rw [he]
  linarith [small b]

noncomputable def mainPart (N s m : ℕ) (w p : Bool) :=
  ideal (Nodal.targetRow N ((s:ℝ)/m) w p) (Nodal.arrayRow N ((s:ℝ)/m) w p)

theorem atPoint (N s : ℕ) (hm : 0 < m) (w p : Bool) (z : Tips) :
    mainPart N s m w p (job s m z) =
    Nodal.readTips (Nodal.targetRow N ((s:ℝ)/m) w p) (Nodal.arrayRow N ((s:ℝ)/m) w p)
      (Nodal.angle N ((s:ℝ)/m)) z := by
  rw [mainPart,jobEq _ _ _ _ (by positivity),Int.cast_natCast,Int.cast_natCast]
  rfl

theorem wholePart (N s t l n : ℕ) (hm : 0 < m) (w p : Bool) (u : Leaf) :
    Direct.interpret N t ((s:ℝ)/m) w p (.whole l n u) =
      mainPart N s m w p (pickJob N t s m (.whole l n u)) +
      Fixed.farValue N ((s:ℝ)/m) l n p u := by
  rw [Direct.interpret,pickJob,atPoint N s hm]
  cases u.tips.getD n Tips.empty <;> rfl

