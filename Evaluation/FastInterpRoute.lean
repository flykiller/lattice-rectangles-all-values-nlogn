import FastPoleConvert
import FastInterpBundle
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}
attribute [local irreducible] CyclicRow.build digits

def RowOK (N L s a c : ℕ) (p : Bool) : RowOutput → Prop
  | .row z v => Packet N L s 2 a c p z v.second ∧ Packet N L s 1 a c p z v.first
  | _ => True

def SideOK (N L s a c : ℕ) (p : Bool) : Interp.Input → Prop
  | some (_,v) => RowOK N L s a c p v.high ∧ RowOK N L s a c p v.mid ∧
                  RowOK N L s a c p v.low ∧ RowOK N L s a c p v.tail
  | none => True

theorem jobOK (hn : 2^32 ≤ N) (h : Data N L) (hs : s < grid N) (ha : a ≤ 61*L)
    (hc : c ≤ 2*L) (p : Bool) {j : Level.Job} (hj : inRange N j) (hp : proper j) :
    RowOK N L s a c p (execute N s orders p (tables N c) j).data := by
  cases j with
  | empty => trivial
  | one i => trivial
  | row z =>
    have hu : 0 < z.step := (show 0 < z.start ∧ 0 < z.step from hp).2
    simp only [execute,getRow,tables,RowOK]
    exact ⟨packet hn h hs (z:=z) hj hu (d:=2) (.inr rfl) ha hc p,packet hn h hs (z:=z) hj hu (d:=1) (.inl rfl) ha hc p⟩

theorem inputOK (hn : 2^32 ≤ N) (h : Data N L) (hs : s < grid N) (ha : a ≤ 61*L)
    (hc : c ≤ 2*L) (p : Bool) {v : Option Bundle} (hj : orderedJobs N s e v) (hp : orderly N s e v) :
    SideOK N L s a c p (serve N s orders e p (tables N c) v).data := by
  cases v with
  | none => trivial
  | some v =>
    obtain ⟨h1,h2,h3,h4⟩ := hj
    obtain ⟨p1,p2,p3,p4⟩ := hp
    exact ⟨jobOK hn h hs ha hc p h1 p1,jobOK hn h hs ha hc p h2 p2,
      jobOK hn h hs ha hc p h3 p3,jobOK hn h hs ha hc p h4 p4⟩

theorem outputOK {v : Interp.Input} (hv : SideOK N L s a c p v) :
    EndOK orders L (Interp.convertSide orders id N s a (Words.rowBits N) c p
      (Interp.prepare orders N a) v) := by
  have H (z : RowOutput) (hz : RowOK N L s a c p z) :
      AnswerOK orders L (Interp.convertRow orders id N s a (Words.rowBits N) c p
        (Interp.prepare orders N a) z) := by
    cases z with
    | empty => trivial
    | one _ => trivial
    | row z v =>
      obtain ⟨hx,hy⟩ := hz
      exact ⟨hx.2.2.2.2.2.2.2.2.2.2,hy.2.2.2.2.2.2.2.2.2.2⟩
  cases v with
  | none => trivial
  | some t =>
    obtain ⟨h1,h2,h3,h4⟩ := hv
    exact ⟨H _ h1,H _ h2,H _ h3,H _ h4⟩
