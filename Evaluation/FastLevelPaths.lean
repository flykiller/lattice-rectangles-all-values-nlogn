import FastJobParts
import FastLevelProper
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open _root_.Rectangles.Analysis.Tree Finset
variable {e D : ℕ}

noncomputable def shrinkPart (N s : ℕ) (z : Option Part) :=
  (emitPart Build.Q Build.D (reduce N s z).data).data

theorem accessProper (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ht : d ≤ (balanced N).top) (hr : e ≤ N.sqrt) (hv : d ∣ e)
    (hw : Line.spans N d D (localScale N d)) (t : BankZ) :
    proper (partJob N s d (shrinkPart N s
      (access N (Box.model N) (index N d D (Box.model N)) t s d D e).data)) := by
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hc : Nodal.closeTo N s (localScale N d) (Line.angle N s) := by
    intro i hi
    have he : Nodal.turns N (Line.angle N s) i = turns N s i := by
      unfold Nodal.turns Line.angle turns; ring
    rw [he]; exact driftBound (by omega) s hi hm
  rw [access]
  split
  · trivial
  · rename_i h
    have he : 0 < e := Nat.pos_of_ne_zero (fun hz => h (by simp [hz]))
    have hh : e-e/D*D ≤ 2*Line.rad N*localScale N d := by
      rw [← anchorEq h]
      exact hw e hr hv
    have hb : baseScale N ≤ localScale N d := le_max_left _ _
    have hl := Nat.div_mul_le_self e D
    have hz : ((s:ℤ):ℝ)/denominator N = Line.angle N s := by rw [Int.cast_natCast]; rfl
    have hc' := hc
    rw [← hz] at hc'
    have hq := focusProper hn hm hb (scaleCap hn ht) hl hr hh
      (show 0 < denominator N by unfold denominator; positivity) hc'
    simp only [shrinkPart,reduce,emitPart,partJob]
    rw [(gatherEq _ _ _ _ _).1]
    rw [← atCellEq _ hs hd he hr hv] at hq
    exact hq

theorem leafProper (hn : 2^32 ≤ N) (he : e ≤ N.sqrt) (s : ℕ) (w : Bool) :
    proper (leafJob N s e (slice (leaf N s (floorBlock (width N 2) e) (integerAll N w)).data
      (e-floorBlock (width N 2) e) Nodal.orders).data) := by
  classical
  let l := floorBlock (width N 2) e
  have ha : l ≤ N.sqrt := (startLe (leafM N) e).trans he
  have hm : 0 < leafM N := (balanced N).pos
  have hh : e - l ≤ leafM N := by
    change e-start (leafM N) e ≤ leafM N
    unfold start
    have := Nat.mod_add_div (e-1) (leafM N)
    rw [Nat.mul_comm (leafM N)] at this
    have := Nat.mod_lt (e-1) hm
    omega
  have ht (k : LeafKey) : (putLeaf N w k).tips = tipsTable N k := (Build.fillSpec _ _ _).1
  let k := Nodal.leafKey N (Line.angle N s) l
  simp only [leafJob,slice,Series.get]

  rw [leafEq,integerAllEq,Fixed.fetchEq hn ha,ht,tipsTable,
    scanEq Tips.empty (tipsStepAt N k) (tipsAt N k) rfl (fun _ => rfl) hh]
  apply fromCapture (Nodal.captureAll N (Line.angle N s) l (e-l))
  intro i hi
  exact lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hi).1).1

end Rectangles.Analysis.Digits.Fast.Level
