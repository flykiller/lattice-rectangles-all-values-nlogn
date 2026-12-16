import FastDirectPull
namespace Rectangles.Analysis.Digits.Fast.Direct
open Line Line.Fixed Safe Far Level Transfer
open Series (Fraction)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b l r : ℕ} {w p : Bool}

attribute [local irreducible] sources LeafBank.material Box.model
variable {m t : ℕ} {q : Line.Job}

theorem loaded (hn : 2^32 ≤ N) (hm : 0 < m) (hv : Nodal.valid N m q)
    (t : ℕ) (j : Fin 94) (w p : Bool) :
    let a := Transfer.node N t m j
    let x := (a.1:ℝ)/a.2
    let u := loadAt (sources N) N t w a.1 a.2 q
    ‖interpret N t x w p u - runJob N t m w p q j‖ ≤
      stepSize (nodeBits N+2) + Nodal.tolerance N x := by
  intro a x u
  have hs := Nat.sqrt_pos.mpr (by omega : 0 < N)
  have hd : 0 < a.2 := by simp only [a,Transfer.node]; positivity
  have he : x = nodeAngle N t m j := Transfer.nodeEq _ _ _ _
  rw [jobAngleEq (by unfold Line.bins; positivity : 0 < Line.bins N m),← he]
  unfold u
  cases q with
  | whole l r =>
    obtain ⟨hl,hr,hw⟩ := hv
    have hh := wholeEq N t l r a.1 hd w p
    rw [Int.cast_natCast] at hh
    rw [show x = (a.1:ℝ)/a.2 from rfl,hh]
    have h := LeafBank.leafError hn hw (l:=l) (by omega) x w p
    rw [Nat.add_sub_of_le hl] at h
    exact h
  | focused k l r =>
    obtain ⟨hb,ht,hk,hl,hr,hw⟩ := hv
    have hp : 0 < k := lt_of_lt_of_le (by unfold baseScale Line.rad; positivity) hb
    have hc : Nodal.closeTo N t k x := he.symm ▸ Nodal.nodeClose (by omega) hp hm hk t j
    have hi : Nodal.closeTo N t k (((a.1:ℤ):ℝ)/a.2) := by rw [Int.cast_natCast]; exact hc
    have hh := Level.focusEq hn hp hb ht hl hr hw hd hi w p
    rw [Int.cast_natCast] at hh
    rw [packets,interpret,packetValueEq,show x = (a.1:ℝ)/a.2 from rfl,hh]
    exact (Nodal.focusBound hn hb ht hl hr hw hc w p).trans
      (le_add_of_nonneg_left (small _))

