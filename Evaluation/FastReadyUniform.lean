import FastReadyQuery
import FastInterpFinal

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line LeafBank.material LeafPath.computedTree RadialNode.nodes
  RegData.sample CyclicRow.build Interp.prepare Regular.build Fields.build Radial.build
  TransferWidth.slope RadialNode.prepare queryTree queryRows rotationDigits
variable {N s L M l r : ℕ}

-- All three precisions are those in the selected program state.
def bitsAtMode (K N : ℕ) (w p : Bool) : Prop :=
  rotationDigits N ≤ K*precision N ∧
  regularDigits orders N w (queryRows N) ≤ K*precision N ∧
  fieldDigits orders Build.Q N w (queryTree w p N) ≤ K*precision N

theorem actualDigits : ∃ K : ℕ, ∀ N, 2^32 ≤ N → ∀ w p, bitsAtMode K N w p := by
  obtain ⟨d,D,h⟩ := actualModes.precisions Build.Q
  obtain ⟨M,_,_,_,_,_,_,hm⟩ := InterpWidth.uniform
  refine ⟨max (61*TransferWidth.slope M) (max d D), ?_⟩
  intro N hn w p
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hv,_⟩ := hm N hn
  have ha := hv 0 0 0 (_root_.Rectangles.Analysis.Safe.gridAll N).1 (Nat.zero_le _) w p
  rw [InterpWidth.stateEq] at ha
  have hr : rotationDigits N ≤ 61*(TransferWidth.slope M*precision N) := by
    unfold rotationDigits
    exact ha.1
  rw [← Nat.mul_assoc] at hr
  obtain ⟨h₁,h₂⟩ := h w p N hn
  exact ⟨hr.trans (Nat.mul_le_mul_right _ (le_max_left _ _)),
    h₁.trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left _ _))),
    h₂.trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _)))⟩

-- The list charged here is the audit of this exact computation, not a free witness.
def actualBudget (C N s l r : ℕ) (w p : Bool) (hr : r ≤ N.sqrt) : Prop :=
  let a := regularDigits orders N w (queryRows N)
  let A := fieldDigits orders Build.Q N w (queryTree w p N)
  ∃ (h : readyPacket (C*precision N) matrixBits orders Build.Q N s a A w)
    (hx : bothInputs (C*precision N) orders Build.Q N (queryEndsAt N s l r w p)),
    finishBudget C orders Build.Q N l r (Direct.query (RadialNode.prepare N) s l r w p)
      (finishTrace h hr hx l p)

theorem finalProducts :
    ∃ C : ℕ, ∀ N, 2^32 ≤ N → RadialNode.Correct N ∧
      ∀ s l r, s < grid N → ∀ hr : r ≤ N.sqrt, ∀ w p, actualBudget C N s l r w p hr := by
  obtain ⟨M,_,_,_,_,_,_,hm⟩ := InterpWidth.uniform
  obtain ⟨C,hC⟩ := actualModes.ready matrixBits Build.Q (TransferWidth.slope M)
  refine ⟨C, fun N hn ↦ ?_⟩
  obtain ⟨hv,_,ha,_,_,_,_,_,_,_,hz,_⟩ := hm N hn
  have hb : TransferWidth.Bounds N (TransferWidth.slope M*precision N) := hv.2.2.2.1
  refine ⟨ha,?_⟩
  intro s l r hs hr w p
  obtain ⟨hw,hq⟩ := hC w p N s hn hs hb.room
  have ht := (hv.2.2.2.2.2.1 w p).1
  have hx := actualEnds hn hs hr hb hw w p ht (hz s l r hs hr w p)
  refine ⟨hq,hx,?_⟩
  rw [actualFinish]
  exact finishBuilt hn hq hr hx l p

end Rectangles.Analysis.Digits.Fast.RegularCount
