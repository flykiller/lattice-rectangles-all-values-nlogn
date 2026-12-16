import FastIndexCore
import FastReaderCore
import FastBlockCore
import FastLevelRanks
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

variable {l r : ℕ} {x : ℤ}

def fetch (N : ℕ) (T : Box.Store) (x : ℤ) (d : ℕ) : Plan → Data
  | .flat v => .flat v
  | .box c h g =>
    let a := Box.orient N x d c
    let pick := if Box.sq (Box.axisA N x d c) < Box.sq (Box.axisA N x d (transposeZ c)) then g else h
    .box a (direct N T a pick (Box.key N x d a))

theorem fetchBox (N : ℕ) (T : Box.Store) (x : ℤ) (d : ℕ) (c : ChartZ) :
    fetch N T x d (.box c (header N T c) (header N T (transposeZ c))) =
      let a := Box.orient N x d c
      Data.box a (direct N T a (header N T a) (Box.key N x d a)) := by
  simp only [fetch,Box.orient]
  split <;> rfl

theorem samePlan {s t : ℕ} (h : Transfer.cell N s m = Transfer.cell N t m) (T : Box.Store) (l r : ℕ) :
    prepare N T s m l r = prepare N T t m l r := by
  have he (v : ℕ) : Strip.slopeNum N v m = 2*(Transfer.cell N v m:ℤ)+1 := by
    simp [Strip.slopeNum,Strip.cellCount,Transfer.cell,Short.modulus,Int.natCast_ediv]
  have hs : Strip.slopeNum N s m = Strip.slopeNum N t m := by rw [he,he,h]
  have hb : Strip.basis N s m = Strip.basis N t m := by simp only [Strip.basis,hs]
  have ha : Strip.chart N s m l r = Strip.chart N t m l r := by
    simp only [Strip.chart,hb,hs]
  simp only [prepare,ha,Strip.tips,Strip.clipped,hs]

noncomputable def evaluate (N s m : ℕ) (u : ℝ) (w p : Bool) : Data → ℂ
  | .flat v => Nodal.readTips (Nodal.targetRow N u w p) (Nodal.arrayRow N u w p)
      (middle N s m) v
  | .box c q => Box.value N u c w p q

theorem focusEq (hn : 2^32 ≤ N) (hm : 0 < m) (hb : baseScale N ≤ m)
    (ht : m ≤ ceilingScale N) (hl : l ≤ r) (hr : r ≤ N.sqrt)
    (hw : r-l ≤ 2*Line.rad N*m) (hd : 0 < d)
    (hc : Nodal.closeTo N s m ((x:ℝ)/d)) (w p : Bool) :
    evaluate N s m ((x:ℝ)/d) w p
      (fetch N (Box.model N) x d (prepare N (Box.model N) s m l r)) =
      Nodal.focus N s m l r ((x:ℝ)/d) w p := by
  have hk := ht.trans (Line.capBound N)
  have hN : 2 ≤ N := by omega
  unfold prepare Nodal.focus
  dsimp only
  by_cases hf : Strip.flat (Strip.chart N s m l r) = true
  · rw [ite_eq_left hf,ite_eq_left ((Strip.flatEq hm hk s l r).mp hf),fetch,evaluate]
    simp only [Strip.tips,Strip.chartEq hm hk,Strip.clippedEq hm hk,Nodal.rowLookup,Nodal.rowTips]
  · have hh := mt (Strip.flatEq hm hk s l r).mpr hf
    have he := suitableBox (suitableFrom (readyFrom hn) hb) hr hw hh
    have ho := Nodal.orientFits (Nodal.tileFits hc hN hr hm hk he)
    have hq := Box.runEq hd hc hN hm ht (hl.trans hr) he
    have hu := directEq hd hc hN hm ht (hl.trans hr) he
    rw [ite_eq_right hf,ite_eq_right hh,fetchBox]
    dsimp only [evaluate]
    unfold Box.region at hu hq
    rw [hu,Box.orientEq N x hd,Strip.chartEq hm hk]
    rw [Box.orientEq N x hd,Strip.chartEq hm hk] at hq
    rw [Box.valueEq ho hq,Nodal.boxLookupEq ho,Nodal.catalogueRead,Nodal.fetchExact hc hN hm ht (hl.trans hr) he]
    rfl

end Rectangles.Analysis.Digits.Fast.Level
