import FastBatchBound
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


theorem accumulate {x y z u v t : ℂ} {c : ℕ} {a : ℝ}
    (hv : ‖v-t‖ ≤ 8*a + 192*stepSize (c+1))
    (hu : ‖u-v‖ ≤ 48*stepSize (c+1))
    (hz : ‖z-u‖ ≤ 2*stepSize c)
    (hy : ‖y-z‖ ≤ 2*stepSize c)
    (hx : ‖x-y‖ ≤ stepSize c/4) :
    ‖x-t‖ ≤ 8*a + (124+1/4)*stepSize c := by
  have tri {r s t : ℂ} {b g : ℝ} (h : ‖r-s‖ ≤ b) (j : ‖s-t‖ ≤ g) : ‖r-t‖ ≤ b+g :=
    (norm_sub_le_norm_sub_add_norm_sub _ s _).trans (add_le_add h j)
  refine (tri hx (tri hy (tri hz (tri hu hv)))).trans_eq ?_
  rw [show stepSize (c+1) = stepSize c/2 by unfold stepSize; rw [pow_succ]; ring]
  ring

noncomputable def standard (N b c : ℕ) (w p : Bool) (R : ReadZ) (r : Requests d) :=
  run d orders Build.Q N c (coeffBits N+2) (Words.rowBits N) (keepBits N)
    (Regular.sampleBits N) (Words.boxBits N) id w p (Level.model N b R w p)
    (standardRows N (denominator N) (c+1)) (Regular.samples N w) r

theorem atPrecision {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (r : Requests d) (i : Fin d) (hs : (r i).s < grid N) (hr : (r i).r ≤ N.sqrt)
    (c : ℕ) :
    let t := r i
    let x := atIdx (standard N b c w p R r) i
    ‖Series.val x - Safe.sums (balanced N) (Far.targetRow N t.s w p) t.l t.r‖ ≤
      8*wideTol N t.s + (124+1/4)*stepSize c := by
  let j := coeffBits N+2
  let A := Level.model N b R w p
  let T := standardRows N (denominator N) (c+1)
  let v := collect d orders Build.Q N p A T r
  let u := rotate d orders N (Words.rowBits N) (c+1) id p r v
  let z := singles d N c w p r u
  let y := rows d orders N j (keepBits N) c (Regular.sampleBits N) w p (Regular.samples N w) r z
  have h := (Level.preparedSpec hn hs hR (r i).l (r i).r hr w p (c+1)).2.2.2
  have hu := rotateError N j (c+1) w p r v i
  have hz := singlesError (N:=N) (by omega) j c w p r u i
  have hy := rowsError N j c w p r z i
  have hx := finishError N c w p r y i
  have he : atIdx v i = (sampleInterval N (r i).s Build.Q orders p A T (r i).l (r i).r).data :=
    tabEq _ _
  dsimp only at hu
  rw [he] at hu
  exact accumulate h hu hz hy hx

theorem batchSpec {R : ReadZ} (hn : 2^32 ≤ N) (hR : Line.precise N (reader b R))
    (w p : Bool) (r : Requests d) (i : Fin d) (hs : (r i).s < grid N) (hr : (r i).r ≤ N.sqrt)
    (c : ℕ) :
    let t := r i
    let x := atIdx (standard N b (c+7) w p R r) i
    ‖Series.val x - Safe.sums (balanced N) (Far.targetRow N t.s w p) t.l t.r‖ ≤
      8*wideTol N t.s + stepSize c := by
  refine (atPrecision hn hR w p r i hs hr (c+7)).trans (add_le_add le_rfl ?_)
  rw [show stepSize (c+7) = stepSize c/128 by
    unfold stepSize; rw [pow_add]; norm_num; ring]
  linarith [small c]

end Rectangles.Analysis.Digits.Fast.Batch
