import FastTapeResult
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

theorem finishRun {u : Part} {s r : Bank w} {M L : Mem w} {P : Prop}
    (hN : 2^32 ≤ N) (hn : N < 2^w) (hw : 1800 ≤ w)
    (bounds : u.room = 116 ∧ u.len+1 = 12990 ∧ u.time 1+1 = 29195)
    (hr : Run u s M r L) (hl : Keeps M L 32) (hb : (r 5).val = 1 ↔ P) :
    Fits (closed u) N w N ∧
    ∃ (v : State w) (steps cost : ℕ), Runs (closed u) N (⟨0,s,M⟩ : State w) v steps cost ∧
      steps ≤ 29195*w^2 ∧ cost ≤ 175170*w^3 ∧ Keeps M v.mem 32 ∧ ((v.reg 5).val = 1 ↔ P) := by
  obtain ⟨hroom,hlen,ht⟩ := bounds
  have hf : Fits (closed u) N w N := closedFits hn (by omega : u.len+1 ≤ 2^w)
  obtain ⟨x,y,hx,he,hg⟩ := hr.close (N:=N) (by omega) hn (by omega)
  rw [ht] at he hg
  exact ⟨hf,⟨u.len,r,L⟩,x,y,hx,he,hg,hl,hb⟩

open Nodal (orders)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ circuit threshold
set_option maxHeartbeats 3200000
-- A fixed code image. The input descriptors contain literals, precision
-- parameters and root indices only. No evaluated coordinate is supplied.
theorem cutoffRuns (hN : 2^32 ≤ N) (ha : a ≤ precision N)
    (hi : i ≤ 514*Short.radius N) (hj : j ≤ 514*Short.radius N) (hk : k ≤ N.sqrt)
    (t : Fin orders) (s : Bank (Width.widthAt orders N)) (M : Mem (Width.widthAt orders N)) :
    let w := Width.widthAt orders N
    let data := tape orders N a i j k t.val
    let mem := place M data
    data.length = 83 ∧ Fits cutoff N w N ∧
    ∃ (r : State w) (steps cost : ℕ), Runs cutoff N (⟨0,s,mem⟩ : State w) r steps cost ∧
      steps ≤ 29195*w^2 ∧ cost ≤ 175170*w^3 ∧ Keeps mem r.mem 32 ∧
      ((r.reg 5).val = 1 ↔ 1/4 ≤ ‖Words.coords N a i j t + k‖) := by
  let w := Width.widthAt orders N
  have hw : 22*Width.limit orders N+1800 ≤ w := wideEnough (by omega) _
  have hn : N < 2^w := (Width.compareFits orders N).2.1
  obtain ⟨r,L,hr,hl,hb⟩ := testOK t.isLt ha hi hj hk (coordEq N a i j k t) hw s (place M (tape orders N a i j k t.val))
    (placed M _)
  have hw' : 1800 ≤ w := le_trans (Nat.le_add_left _ _) hw
  exact ⟨tapeSize t.isLt ha hi hj hk,finishRun hN hn hw' staticBounds hr hl hb⟩

