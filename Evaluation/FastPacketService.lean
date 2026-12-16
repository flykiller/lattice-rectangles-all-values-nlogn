import FastRamService
import FastPacketFinish

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open CyclicRow.Ram.Flow
open Rectangles.Paper (State Runs init wrap)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {C m n q N s l r a A : ℕ} {x : Single.Output × Single.Output} {w p : Bool}

-- Statements about calls on a common table. The schedule that produces the
-- operands in registers is a separate part of the proof.
def FastPairs (a N k : ℕ) (M : Mem (a * precision N)) (ps : Pairs) :=
  (∀ op ∈ ps, Handles a N M op.1 op.2) ∧ ps.length ≤ k ∧
  ps.length*(ticks a + 7) ≤ k*(ticks a + 7) ∧
  ps.length*(6*(a*precision N)*(ticks a + 7)) ≤ k*(6*a*(ticks a + 7))*precision N

theorem fastPairs {D k E : ℕ} {M : Mem (D*precision N)} {ps : Pairs}
    (hn : 2^32 ≤ N) (ha : 2 ≤ D) (hw : E+1 < D*precision N)
    (ht : Saved (tableSpace N) N (digitBits N) M)
    (hs : Safe E ps) (hk : ps.length ≤ k) : FastPairs D N k M ps := by
  refine ⟨fun op ho ↦ handleProduct hn ha rfl ht hw (hs op ho).2.2,hk,
    Nat.mul_le_mul_right _ hk,?_⟩
  exact (Nat.mul_le_mul_right _ hk).trans_eq (by ring)

theorem finishPairs {M : Mem (queryFactor n q C*precision N)}
    (hn : 2^32 ≤ N) (ht : Saved (tableSpace N) N (digitBits N) M)
    (h : readyPacket (C*precision N) m n q N s a A w) (hr : r ≤ N.sqrt)
    (hx : bothInputs (C*precision N) n q N x) (l : ℕ) (p : Bool) :
    FastPairs (queryFactor n q C) N (7*intervalCost n q) M (finishTrace h hr hx l p) := by
  let H := intervalAudit (fun hl : l ≤ r ↦ PacketSource.interval h hx.1 hx.2 hl hr w p)
  exact fastPairs hn (Nat.le_add_left _ _) (queryRoom _ _ _ _ (precisionPos N)) ht H.safe H.length

-- The witnesses for preparation are chosen once, before the query and the mode.
theorem sharedProducts (hn : 2^32 ≤ N) (C n q : ℕ) :
    let D := queryFactor n q C
    let W := D * precision N
    Rectangles.Paper.Fits setup.program N W (tableSpace N) ∧
    Rectangles.Paper.Fits (productQuery D).program N W (tableSpace N) ∧
    ∃ (st : State W) (cost : ℕ),
      Runs setup.program (tableSpace N) (init W N) st (setupTicks N+1) cost ∧
      setupTicks N+1 ≤ 5*precision N + 18*N + 22 ∧ cost ≤ 6*W*(setupTicks N+1) ∧
      (∀ i < N, st.mem i = wrap W 0) ∧
      ∀ (m s a A l r : ℕ) (w p : Bool) (x : Single.Output × Single.Output)
        (h : readyPacket (C*precision N) m n q N s a A w) (hr : r ≤ N.sqrt)
        (hx : bothInputs (C*precision N) n q N x),
        FastPairs D N (7*intervalCost n q) st.mem (finishTrace h hr hx l p) := by
  intro D W
  have ha : 2 ≤ D := Nat.le_add_left _ _
  obtain ⟨hf,st,c,hr,hc,_,ht,hz⟩ := setupRuns hn ha (rfl : W = D*precision N)
  exact ⟨hf,queryFits hn ha rfl,st,c,hr,setupCost hn,hc,hz,
    fun _ _ _ _ _ _ _ _ _ h hu hx ↦ finishPairs hn ht h hu hx _ _⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
