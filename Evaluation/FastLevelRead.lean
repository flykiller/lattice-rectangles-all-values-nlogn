import FastLevelAccess
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s m b k d D u j : ℕ} {w p : Bool}

variable {e : ℕ}

noncomputable def partValue (N s d k : ℕ) (w p : Bool) : Option Part → ℂ
  | none => 0
  | some z => stackEval N s (Transfer.decode k z.far) +
      Level.evaluate N s (localScale N d) (Line.angle N s) w p z.near

theorem accessEq (hn : 2^32 ≤ N) (hs : s < grid N) (hd : 0 < d)
    (ht : d ≤ (balanced N).top) (hr : e ≤ N.sqrt) (hv : d ∣ e)
    (hw : Line.spans N d D (localScale N d)) (k : ℕ) (t : BankZ) (w p : Bool) :
    partValue N s d k w p (access N (Box.model N) (index N d D (Box.model N)) t s d D e).data =
      Build.readLevel (Build.book N) N s d D (localScale N d) w p (restore k t) e := by
  have hm : 0 < localScale N d := hd.trans_le (le_max_right _ _)
  have hc : Nodal.closeTo N s (localScale N d) (Line.angle N s) := by
    intro i hi
    have he : Nodal.turns N (Line.angle N s) i = turns N s i := by
      unfold Nodal.turns Line.angle turns; ring
    rw [he]; exact driftBound (by omega) s hi hm
  rw [access,Build.readLevel]
  split
  · rfl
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
    have hq := focusEq hn hm hb (scaleCap hn ht) hl hr hh
      (show 0 < denominator N by unfold denominator; positivity) hc' w p
    rw [hz] at hq
    change stackEval N s (Transfer.decode k ((t.getD (e/d) #[]).getD
      (Transfer.cell N s (localSize N d)) [])) +
      Level.evaluate N s (localScale N d) (Line.angle N s) w p
        (gather N (Box.model N) s (denominator N)
          (atCell N s d e (index N d D (Box.model N)))).data = _
    rw [(gatherEq _ _ _ _ _).1,atCellEq _ hs hd he hr hv,hq,
        Build.focusEq hn hb (scaleCap hn ht) hl hr hh hc,atRow,Transfer.getEq,Transfer.cellEq]
    rfl

end Rectangles.Analysis.Digits.Fast.Level
