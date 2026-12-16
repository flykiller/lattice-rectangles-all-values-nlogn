import FastTransferStage
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

attribute [local irreducible] Catalogue.makeLine Transfer.line Transfer.fit Transfer.delta Transfer.roll

def levelsAt (N : ℕ) (w p : Bool) :=
  Level.build (Catalogue.makeLine Catalogue.columns) (Direct.bits N) (coeffBits N+2) N w p (NodeEval.nodes N)

def LayersOK (N L : ℕ) (w p : Bool) :=
  let v := levelsAt N w p
  let l := Level.width N 2
  let m := Level.width N 3
  let h := Level.width N 4
  stageOK N L l m 0 w p none ∧
  stageOK N L m h 1 w p (Level.choose N l m v.low) ∧
  stageOK N L h 0 2 w p (Level.choose N m h v.mid) ∧
  BankOK (2^(8*L)) v.low ∧ BankOK (2^(9*L)) v.mid ∧ BankOK (2^(10*L)) v.high ∧
  Bounded 1 v.low ∧ Bounded 2 v.mid ∧ Bounded 3 v.high

theorem layers (hn : 2^32 ≤ N) (hs : Size N L) (w p : Bool) : LayersOK N L w p := by
  let X := balanced N
  have hl := Nat.le_of_dvd X.midPos X.divides
  have hm := Nat.le_of_dvd X.topPos X.divides'
  obtain ⟨_,ht,hu,_⟩ := Line.levels N
  unfold LayersOK
  intro v l m h
  have hv : Visits N l m none :=
    ⟨X.pos,hl.trans hm,X.divides,spanChild X.midPos hu,Nodal.baseFeeds _ _ _⟩
  have ha := oneStage (h:=0) hn hs hv trivial w p
  have hv' : Visits N m h (Level.choose N l m v.low) := by
    refine ⟨X.midPos,hm,X.divides',spanChild X.topPos ht,?_⟩
    rw [chooseEq]
    exact Nodal.childFeeds hn (hl.trans hm) hu _
  have hb := oneStage (h:=1) hn hs hv' (chooseOK ha.2 N l m) w p
  have hv'' : Visits N h 0 (Level.choose N m h v.mid) := by
    refine ⟨X.topPos,le_rfl,dvd_zero _,spanRoot N,?_⟩
    rw [chooseEq]
    exact Nodal.childFeeds hn hm ht _
  have hc := oneStage (h:=2) hn hs hv'' (chooseOK hb.2 N m h) w p
  exact ⟨ha,hb,hc,ha.2,hb.2,hc.2,Level.depth _ _ _ _ _ _ _⟩
