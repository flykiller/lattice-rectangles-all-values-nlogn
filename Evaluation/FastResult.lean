import FastLive
import FastOrder
import FastEngine

noncomputable section
namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed Spread Spread.TwoPass
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N : ℕ}

def input (N : ℕ) : Payload := ⟨digitsAt N false,digitsAt N true,samples N⟩

theorem orderAccurate (N : ℕ) (ord : Bool) : Transfer.Accurate N ord (digitsAt N ord) := by
  intro s hs
  simp only [digitsAt,spectrumEq ord hs]
  exact encodeBound _ _

theorem ready (hn : 2 ≤ N) : Ready N (input N) :=
  ⟨orderAccurate N false,orderAccurate N true,(sampleSpec hn).1,(sampleSpec hn).2⟩

def run (N : ℕ) : Array ℤ :=
  if 2 ≤ N then compute N (input N) else Array.replicate N 0

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  unfold run
  split
  · rename_i h
    exact computed h (ready h)
  · rename_i h
    simpa only [Memo.run,ite_eq_right h] using Memo.correct N

theorem equal (N : ℕ) : run N = Memo.run N := by
  obtain ⟨hs,he⟩ := correct N
  obtain ⟨hd,hf⟩ := Memo.correct N
  apply Array.ext (hs.trans hd.symm)
  intro i hi hj
  have h := (he i (hi.trans_eq hs)).trans (hf i (hj.trans_eq hd)).symm
  simpa [Array.getD_eq_getD_getElem?,hi,hj] using h

-- These are individual charges. The group transforms and window are not
-- counted by this theorem.
def sweepJobs (N : ℕ) :=
  (Sweep.events N).length + 2*grid N + (walk (integerBuild N) N (grid N)).visits

theorem accounting (hn : 2^32 ≤ N) :
    (run N).size = N ∧
    (∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ)) ∧
    (updates N : ℝ) ≤ 512*N*Real.log N ∧
    jobs N (input N) + sweepJobs N + Final.tableCharge N ≤
      (89398 + Final.tabConstant)*N*(precision N+1) ∧
    cells N (input N) + slots N ≤ 348*N+130 := by
  have h : 2 ≤ N := by omega
  obtain ⟨hj,hc⟩ := costs h (ready h)
  have he : sweepJobs N = Sweep.indexWork N := by
    rw [sweepJobs,(walkSpec (integerBuild N) h (le_refl (grid N))).2.1]
    rfl
  refine ⟨(correct N).1,(correct N).2,updatesBound h,?_,?_⟩
  · rw [he]
    exact (Nat.add_le_add (Nat.add_le_add hj (Sweep.bounds h).1)
      (Final.tableCostExact hn)).trans_eq (by ring)
  · have := slotsBound N
    omega

end Rectangles.Analysis.Digits.Fast
