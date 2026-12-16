import FastFieldFinish
namespace Rectangles.Analysis.Digits.Fast.Interval
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Transfer

structure Output where
  value : Fraction
  sampleReads : ℕ
  centerOps : ℕ

-- All table and scale arguments are explicit. The counters cover only their named stages.
def query (n q N s l r c j rowBits leafBits regBits boxBits : ℕ)
    (h : Fin n → Fin orders) (w p : Bool) (t : PreparedZ) (T : RowTables)
    (samples : Fin n → VecZ) : Output :=
  let v := sampleInterval N s q n p t T l r
  let y := Interp.run n h N s rowBits (c+1) p v.data
  let z := Single.run N s c w p y
  let u := Parts.run n N s j l r leafBits c regBits w p samples z
  let x := Fields.run n q N s boxBits c regBits w p samples u
  ⟨x,v.reads,sideWork v.data.1 + sideWork v.data.2⟩

noncomputable def standard (N s l r b c : ℕ) (w p : Bool) (R : ReadZ) :=
  query orders Build.Q N s l r c (coeffBits N+2) (Words.rowBits N) (keepBits N)
    (Regular.sampleBits N) (Words.boxBits N) id w p (Level.model N b R w p)
    (standardRows N (denominator N) (c+1)) (Regular.samples N w)

theorem atPrecision {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let x := standard N s l r b c w p R
    x.centerOps ≤ 488 ∧ x.sampleReads ≤ sampleCap Build.Q Build.D ∧
    ‖Series.val x.value - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + (124+1/4)*stepSize c := by
  let t := Level.model N b R w p
  let T := standardRows N (denominator N) (c+1)
  let v := sampleInterval N s Build.Q Build.D p t T l r
  let y := Interp.run orders id N s (Words.rowBits N) (c+1) p v.data
  let z := Single.run N s c w p y
  let u := Parts.run orders N s (coeffBits N+2) l r (keepBits N) c
    (Regular.sampleBits N) w p (Regular.samples N w) z
  obtain ⟨he,hv,hz⟩ := Parts.intervalSpec hn hs hR l r hr w p c
  refine ⟨he,hv,?_⟩
  have hx := Fields.runError N s c w p u
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hx hz).trans_eq ?_)
  ring

theorem querySpec {R : ReadZ} (hn : 2^32 ≤ N) (hs : s < grid N)
    (hR : Line.precise N (reader b R)) (l r : ℕ) (hr : r ≤ N.sqrt) (w p : Bool) (c : ℕ) :
    let x := standard N s l r b (c+7) w p R
    x.centerOps ≤ 488 ∧ x.sampleReads ≤ sampleCap Build.Q Build.D ∧
    ‖Series.val x.value - Safe.sums (balanced N) (Far.targetRow N s w p) l r‖ ≤
      8*wideTol N s + stepSize c := by
  obtain ⟨he,hv,hz⟩ := atPrecision hn hs hR l r hr w p (c+7)
  refine ⟨he,hv,hz.trans (add_le_add le_rfl ?_)⟩
  rw [show stepSize (c+7) = stepSize c/128 by
    unfold stepSize; rw [pow_add]; norm_num; ring]
  linarith [small c]

end Rectangles.Analysis.Digits.Fast.Interval
