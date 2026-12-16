import FastPileBound
import FastFarCore
import FastTransferVisits
import FastTransferMix
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

attribute [local irreducible] Catalogue.makeLine Transfer.line

def ChildOK (b : ℕ) : ChildZ → Prop
  | none => True
  | some (_,T) => BankOK b T

theorem mergeOK {x y : Pile} (hx : PileOK b x) (hy : PileOK c y) :
    PileOK (b+c) (Transfer.merge x y) := by
  induction x generalizing y with
  | nil => simp [Transfer.merge,PileOK]
  | cons a xs ih =>
    cases y with
    | nil => simp [Transfer.merge,PileOK]
    | cons d ys =>
      have hh := ih (fun v hv => hx v (List.mem_cons_of_mem _ hv))
        (y:=ys) (fun v hv => hy v (List.mem_cons_of_mem _ hv))
      rw [Transfer.merge]
      intro v hv
      rcases List.mem_cons.mp hv with rfl|ht
      · intro i
        simp only [Transfer.plus,tabGet _ _ i.isLt]
        exact (hx a List.mem_cons_self i).add (hy d List.mem_cons_self i)
      · exact hh v ht

theorem chooseOK {T : BankZ} (h : BankOK b T) (N u d : ℕ) :
    ChildOK b (Level.choose N u d T) := by
  unfold Level.choose
  split
  · exact h
  · trivial

theorem inherited (hc : ChildOK b C) (N t r : ℕ) :
    PileOK b (inheritZ N t r C) := by
  cases C with
  | none => simp [inheritZ,PileOK]
  | some x => exact (show BankOK b x.2 from hc) _ _

def built (N d D : ℕ) (w p : Bool) (C : ChildZ) :=
  stage (Catalogue.makeLine Catalogue.columns) (Direct.bits N) (coeffBits N+2) N d D w p
    (NodeEval.nodes N) C

def tracked (N L d D : ℕ) (w p : Bool) (C : ChildZ) :=
  ∀ j < N.sqrt/d, ∀ t, DeltaOK N L d D j t w p C ∧ MatrixOK N L (changeAt N d D j t w p C)

theorem trackedOK (hn : 2^32 ≤ N) (hs : Size N L) (hv : Visits N d D C) (w p : Bool) :
    tracked N L d D w p C := by
  intro j hj t
  have hh := changes hn hs hv hj t w p
  exact ⟨hh,mix hs (fun i => (hh i).2.2)⟩
