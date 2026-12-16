import FastExactJoin
import FastPanelChartBound
import FastPanelMemory

namespace Rectangles.Analysis.Digits.Fast.Exact
open Line Line.Fixed Safe Finset Far Line.ZTransform
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

open RegularCount CyclicRow.Ram.Flow.Cells CyclicRow.Ram.Flow.Cells.Setup
open CyclicRow.Ram.Flow.Cells.World CyclicRow.Ram.Flow.Cells.Setup.SeriesWork

theorem measureLayout : Frame.Measured Panel.layout := by
  have p : Frame.Measured Panel.pairCode := Frame.Measured.pair Frame.FixedWidth.vec.measured _
  have c : Frame.Measured Panel.coefficients := p.array _
  have r : Frame.Measured Panel.rows := c.array _
  have a : Frame.Measured Panel.chart := r.array _
  intro α W n v h
  exact Frame.Measured.via (Frame.Measured.pair a Codec.points) (fun t : Panel.Cache ↦ (t.bank,t.panel)) (a' := v) h

def panel (g : ℕ) :=
  Panel.layout.via (fun N => Panel.prepare N g (Panel.storedBits N g))

theorem panelBound (g : ℕ) : Tapes.Bound (panel g) := by
  have hw : BSize.Linear (fun N => Panel.storedBits N g) :=
    ⟨_,fun N _ ↦ Panel.storedWidth N g⟩
  apply Tapes.Bound.ofFamily (k := Panel.memoryFactor g*2) measureLayout (Panel.family g hw)
  intro N hn
  apply (Panel.tableSize (N:=N) (by omega) g _).trans
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

noncomputable def working := (Assembly.whole.both (panel Signal.accuracy)).both (Arena.column samples)

theorem workingBound : Tapes.Bound working :=
  (Assembly.wholeBound.both (panelBound _)).both sampleLayout

theorem workingSpace :
    ∃ a K : ℕ, 2048 ≤ a ∧ ∀ N, 2^32 ≤ N →
      Arena.endAt working N + 9 ≤ K*(N+1) ∧ K*(N+1) ≤ 2^(a*precision N) ∧
        Enclosed (2^(a*precision N)) (working.pack N) := by
  obtain ⟨K,hK⟩ := Arena.endBound workingBound
  obtain ⟨A,hA⟩ := BSize.Family.uniform workingBound.digits
  let a := K+1+A+2048
  refine ⟨a,K,by unfold a; omega,fun N hn => ⟨hK N hn,Arena.enoughSpace (by unfold a; omega) N,?_⟩⟩
  exact (hA N hn).up (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (show A ≤ a by unfold a; omega)))

end Rectangles.Analysis.Digits.Fast.Exact
