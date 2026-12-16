import FastBatch
namespace Rectangles.Analysis.Digits.Fast.Batch
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Transfer
variable {d : ℕ}


theorem sharedStep (c : ℕ) (f : Fin d → ℕ) (i : Fin d) :
    (f i:ℝ)*stepSize (c+extra (peak d f)) ≤ stepSize c/4 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (peakBound f i)) (small _)).trans (extraStep _ _)

theorem rotateError (N j c : ℕ) (w p : Bool) (r : Requests d) (v : Vector Inputs d)
    (i : Fin d) :
    let t := r i
    let x := atIdx v i
    let y := atIdx (rotate d orders N (Words.rowBits N) c id p r v) i
    ‖Interp.result N t.s j t.l t.r w p y -
      (servedValue N t.s j t.r c w p x.1 - servedValue N t.s j (t.l-1) c w p x.2)‖ ≤
      48*stepSize c := by
  intro t x y
  let f := fun u => Interp.limit orders id N p (atIdx v u)
  unfold y
  simp only [rotate,tabEq]
  refine (Interp.errorWith N t.s j t.l t.r (c+extra (peak d f)) c w p x).trans ?_
  exact (mul_le_mul_of_nonneg_left (sharedStep c f i) (by norm_num : (0:ℝ) ≤ 192)).trans_eq (by ring)

theorem singlesError (hn : 2 ≤ N) (j c : ℕ) (w p : Bool) (r : Requests d)
    (v : Vector Rotated d) (i : Fin d) :
    let t := r i
    let y := atIdx (singles d N c w p r v) i
    ‖Single.result N t.s j t.l t.r w p y -
      Interp.result N t.s j t.l t.r w p (atIdx v i)‖ ≤ 2*stepSize c := by
  simp only [singles,tabEq]
  exact Single.errorWith hn _ _ _ _ _ _ _ _ (peakBound (fun u => Single.indexBound (atIdx v u)) i)

theorem rowsError (N j c : ℕ) (w p : Bool) (r : Requests d) (v : Vector Terms d)
    (i : Fin d) :
    let t := r i
    let y := atIdx (rows d orders N j (keepBits N) c (Regular.sampleBits N)
      w p (Regular.samples N w) r v) i
    ‖Parts.result N t.s w p y - Single.result N t.s j t.l t.r w p (atIdx v i)‖ ≤
      2*stepSize c := by
  intro t y
  let f := fun u => Parts.budget orders N (r u).s (Regular.mass N w) p (atIdx v u)
  unfold y
  simp only [rows,tabEq]
  refine (Parts.errorWith N t.s j t.l t.r (c+extra (peak d f)) w p (atIdx v i)).trans ?_
  exact (mul_le_mul_of_nonneg_left (sharedStep c f i) (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by ring)

theorem finishError (N c : ℕ) (w p : Bool) (r : Requests d) (v : Vector Sides d)
    (i : Fin d) :
    let y := atIdx (finish d orders Build.Q N (Words.boxBits N) c (Regular.sampleBits N)
      w p (Regular.samples N w) r v) i
    ‖Series.val y - Parts.result N (r i).s w p (atIdx v i)‖ ≤ stepSize c/4 := by
  let f := fun u => Fields.budget orders Build.Q N (r u).s (Regular.mass N w) w p (atIdx v u)
  simp only [finish,tabEq]
  exact (Fields.errorWith N (r i).s (c+extra (peak d f)) w p (atIdx v i)).trans (sharedStep c f i)

end Rectangles.Analysis.Digits.Fast.Batch
