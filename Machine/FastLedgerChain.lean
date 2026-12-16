import FastLedgerPathRead

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}

namespace Issued

def inputs : World ℕ where
  N := id
  loaded N m M := 10 < m ∧ M 9 = ((N:ℤ):Word _) ∧ M 10 = ((N.sqrt:ℤ):Word _)
  keep hk h g := ⟨h.1,(g 9 le_rfl (Or.inl (by omega))).trans h.2.1,
    (g 10 (by decide) (Or.inl (by omega))).trans h.2.2⟩

theorem grid : Cubes.Grid inputs := by
  obtain ⟨k,hk⟩ := BSize.identity
  constructor
  · apply Field.num (n:=fun _ ↦ 9) _ (Num.const _)
    refine ⟨⟨k,fun x hx ↦ TransferWidth.smallNat (hk _ hx)⟩,?_⟩
    intro x m w M h
    exact ⟨(by decide : 9 ≤ 10).trans_lt h.1,h.2.1⟩
  · apply Field.num (n:=fun _ ↦ 10) _ (Num.const _)
    exact ⟨⟨k,fun x hx ↦ TransferWidth.smallNat ((Nat.sqrt_le_self x).trans (hk _ hx))⟩,
      fun _ _ _ _ h ↦ ⟨h.1,h.2.2⟩⟩

theorem record (g : Limited (big inputs) (fun x ↦ e.pack ((big inputs).N x))) :
    BSize.Record e := by
  obtain ⟨a,ha⟩ := g
  exact ⟨_,(BSize.Linear.bit.mul a).power,fun N hn ↦ ha ⟨N,hn⟩ hn⟩

def Total (W : World α) (e : Codec ℕ) :=
  Issued W (fun x ↦ e.pack (W.N x)) (fun x ↦ W.N x*precision (W.N x))

theorem total (h : Issued W (fun x ↦ e.pack (W.N x)) t) (k : ℕ)
    (ht : ∀ x, 2^32 ≤ W.N x → t x ≤ k*(W.N x*precision (W.N x))) :
    Total W e := ⟨h.emit.rescale k ht,h.small⟩

theorem recipe (m : Measured e) (l : Tapes.LinearSpace e)
    (h : ∀ {α : Type} {W : World α}, Cook.Inputs W → Total W e) :
    Arena.Recipe e := by
  refine ⟨⟨m,record (e:=e) (h (Cook.bigInputs grid)).small,l⟩,?_⟩
  intro α W g
  exact Tapes.Makes.onLarge (h (Cook.bigInputs g)).emit

theorem chain (a : Arena.Recipe d) (m : Measured e) (l : Tapes.LinearSpace e)
    (step : ∀ {α : Type} {W : World α}, Cook.Inputs W → Tapes.Present W d → Total W e) :
    Arena.Recipe (d.both e) := by
  have g := Cook.bigInputs grid
  let xs := fun x ↦ d.pack ((big inputs).N x)
  let U := prefixAt (big inputs) xs
  have v : Extends U (big inputs) id := ⟨fun _ ↦ rfl,fun y ↦ y.1⟩
  have hd : Tapes.Present U d :=
    received (F:=d) (f:=(big inputs).N) (Limited.ofFamily a.bound.digits _)
  have hc : BSize.Record e := record (e:=e) (step (g.extend v) hd).small
  refine a.next ⟨m,hc,l⟩ ?_
  intro α W u hp
  have hw : Extends (big W) W Subtype.val := ⟨fun _ ↦ rfl,fun y ↦ y⟩
  exact Tapes.Makes.onLarge (step (Cook.bigInputs u) (hp.extend hw)).emit

end Issued
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
