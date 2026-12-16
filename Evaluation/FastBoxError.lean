import FastBoxResult
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Build
variable {d : ℕ} {x : ℤ}

-- Read a field by its numeric index without decoding the rest of the block.
theorem fieldEq {u : ℝ} {q : Nodal.Address × Block}
    (hq : decode N q =
      (Nodal.prepare C.s,concrete Q D (growthR N) C.s (Nodal.frameChart N u C)))
    (a : Fin 3) (t : Singular Q ⊕ Regular D) :
    let v := read q.1 q.2 (Build.code Q D (a,t)).val
    unpack (Words.boxBits N) v.1 - unpack (Words.boxBits N) v.2 =
      ∑ i ∈ areaZ C.s, Build.raw Q D (growthR N) (Nodal.frameChart N u C) a t i := by
  dsimp only
  rw [readEq]
  change readField Q D (decode N q).2 (decode N q).1 a t = _
  rw [hq]
  dsimp only
  rw [readFieldEq,intervalReadEq _ _ _ _ _ C.s.ordered]
  rfl

noncomputable def value (N : ℕ) (u : ℝ) (C : ChartZ) (w p : Bool) (q : Nodal.Address × Block) :=
  evaluate (decode N q).2 (decode N q).1 (weightZ N C p) w (growthR N)
    (diffZ N (Nodal.offZ N u C)) (diffZ N (Nodal.slZ N u C)) (Nodal.scaleZ N u C) +
  Nodal.readTips (Nodal.targetRow N u w p) (Nodal.arrayRow N u w p)
    (Nodal.angle N u) (residual C q.1 q.2)

theorem valueEq {u : ℝ} (hc : Nodal.Fits N u C) {q : Nodal.Address × Block}
    (hq : decode N q =
      (Nodal.prepare C.s,concrete Q D (growthR N) C.s (Nodal.frameChart N u C))) (w p : Bool) :
    value N u C w p q = Nodal.chartRead N u C w p := by
  rw [value,Nodal.readTipsEq (excluded hc hq),hq]
  dsimp only
  rw [evaluateEq]
  rfl

theorem boxError (hd : 0 < d) (hcl : Nodal.closeTo N s m ((x:ℝ)/d)) (hfast : 2^32 ≤ N)
    (hm : 0 < m) (ht : m ≤ ceilingScale N) (hl : l ≤ N.sqrt) (hr : r ≤ N.sqrt)
    (he : enabled N s m l r) (w p : Bool) :
    let C := region N s m l r x d
    let u := (x:ℝ)/d
    let S := chartSet (Strip.chart N s m l r)
    ‖value N u C w p (run N (model N) C x d) - ∑ i ∈ S, Nodal.targetRow N u w p i‖ ≤
      S.card * (Nodal.tolerance N u / N.sqrt) := by
  have hN : 2 ≤ N := by omega
  have hk := ht.trans (Line.capBound N)
  have hc : Nodal.Fits N ((x:ℝ)/d) (region N s m l r x d) := by
    rw [regionEq hd hm ht]
    exact Nodal.orientFits (Nodal.tileFits hcl hN hr hm hk he)
  dsimp only
  rw [valueEq hc (runEq hd hcl hN hm ht hl he)]
  have hh := Nodal.chartBudget hfast hc w p
  rw [regionEq hd hm ht,Nodal.orientSet] at hh
  rw [regionEq hd hm ht,Strip.chartEq hm hk]
  exact hh

end Rectangles.Analysis.Digits.Fast.Box
