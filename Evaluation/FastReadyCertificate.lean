import FastReadyUniform
import FastPacketService

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open Nodal (orders)
open CyclicRow.Ram.Flow
open Rectangles.Paper (State Runs init wrap)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Transfer.line
  Catalogue.makeLine RadialNode.nodes RadialNode.prepare Regular.build Fields.build
  TransferWidth.slope queryEndsAt queryRows rotationDigits

theorem preparedLayers :
    ∃ B : ℕ, ∀ N, 2^32 ≤ N → ∀ w p, layersFit (B*precision N) (queryTree w p N).layers := by
  obtain ⟨M,_,_,_,_,_,_,hm⟩ := InterpWidth.uniform
  refine ⟨TransferWidth.slope M,?_⟩
  intro N hn w p
  have ht := ((hm N hn).1.2.2.2.2.2.1 w p).1
  exact actualLayers w p ht

def sourcesForQuery (C N s l r : ℕ) (w p : Bool) : Prop :=
  let a := regularDigits orders N w (queryRows N)
  let A := fieldDigits orders Build.Q N w (queryTree w p N)
  readyPacket (C*precision N) matrixBits orders Build.Q N s a A w ∧
    bothInputs (C*precision N) orders Build.Q N (queryEndsAt N s l r w p)

theorem preparedInputs :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N → ∀ s l r, s < grid N → r ≤ N.sqrt →
      ∀ w p, sourcesForQuery C N s l r w p := by
  obtain ⟨C,h⟩ := finalProducts
  refine ⟨C,?_⟩
  intro N hn s l r hs hr w p
  obtain ⟨ht,hx,_⟩ := (h N hn).2 s l r hs hr w p
  exact ⟨ht,hx⟩

def selectedData (C N s l r : ℕ) (w p : Bool) : Prop :=
  let L := C*precision N
  let a := regularDigits orders N w (queryRows N)
  let A := fieldDigits orders Build.Q N w (queryTree w p N)
  let c := Catalogue.sampleWidth orders N
  let v := nodeSamples orders N w
  IntervalData (packetWidth orders L) L L orders Build.Q N s (coeffBits N+2) l r
    (Catalogue.leafWidth matrixBits orders N) (Catalogue.width orders Build.Q N) a c w p
    ((Regular.common N).eval a) v (Interp.roots orders a)
    (fieldBank orders N A c ((Regular.common N).eval A) v (Interp.roots orders A)
      (inverseScale N A)) (queryEndsAt N s l r w p)

theorem preparedInterval :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N → ∀ s l r, s < grid N → l ≤ r → r ≤ N.sqrt →
      ∀ w p, selectedData C N s l r w p := by
  obtain ⟨C,h⟩ := preparedInputs
  refine ⟨C,?_⟩
  intro N hn s l r hs hl hr w p
  obtain ⟨ht,hx,hy⟩ := h N hn s l r hs hr w p
  exact PacketSource.interval ht hx hy hl hr w p

/-- All four modes share a single multiplication table, built before
    the interval, grid point and mode are selected. Operand placement
    is dealt with by the RAM schedule. -/
theorem preparedProducts :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N →
      let D := queryFactor orders Build.Q C
      let W := D * precision N
      Rectangles.Paper.Fits CyclicRow.Ram.Flow.setup.program N W (tableSpace N) ∧
      Rectangles.Paper.Fits (productQuery D).program N W (tableSpace N) ∧
      ∃ (st : State W) (cost : ℕ),
      Runs CyclicRow.Ram.Flow.setup.program (tableSpace N) (init W N) st (setupTicks N+1) cost ∧
      setupTicks N+1 ≤ 5*precision N + 18*N + 22 ∧ cost ≤ 6*W*(setupTicks N+1) ∧
      (∀ i < N, st.mem i = wrap W 0) ∧ RadialNode.Correct N ∧
      ∀ s l r, s < grid N → ∀ hr : r ≤ N.sqrt, ∀ w p,
        let a := regularDigits orders N w (queryRows N)
        let A := fieldDigits orders Build.Q N w (queryTree w p N)
        ∃ (h : readyPacket (C*precision N) matrixBits orders Build.Q N s a A w)
          (hx : bothInputs (C*precision N) orders Build.Q N (queryEndsAt N s l r w p)),
          let ps := finishTrace h hr hx l p
          finishBudget C orders Build.Q N l r (Direct.query (RadialNode.prepare N) s l r w p) ps ∧
            FastPairs D N (7*intervalCost orders Build.Q) st.mem ps := by
  obtain ⟨C,h⟩ := finalProducts
  refine ⟨C,?_⟩
  intro N hn D W
  obtain ⟨hf,hq,st,c,hr,hk,hb,hz,hops⟩ := sharedProducts hn C orders Build.Q
  obtain ⟨hcorrect,hu⟩ := h N hn
  refine ⟨hf,hq,st,c,hr,hk,hb,hz,hcorrect,?_⟩
  intro s l r hs he w p a A
  obtain ⟨ht,hx,hb⟩ := hu s l r hs he w p
  exact ⟨ht,hx,hb,hops _ _ _ _ l r w p _ ht he hx⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
