import FastLedgerBinsWidth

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
namespace Bins
open Strand Ledger.Group
variable {d' e' r l : ℕ} {u v : ℕ → ℤ}
variable {addr : α → ℕ → ℕ} {f : α → ℕ → ℤ}

def output := Codec.unsigned.pair code
def result (p n : ℕ) (a : ℕ → ℕ) (g : ℕ → ℤ) := (n,state p a g n)
def cost (p n : ℕ) := Patch.fee (4*p+1) n

theorem measureOutput : Measured output := Measured.pair measure _

theorem words (p n : ℕ) (a : ℕ → ℕ) (g : ℕ → ℤ) :
    (output.pack (result p n a g)).length = 2*p+3 := by
  rw [output,result,Codec.pairLength,state,len,FixedWidth.unsigned]
  omega

theorem load (g : Packed W code (fun x ↦ row (p x) (f x)))
    (hi : Num W.env n) (hl : ∀ x, n x < p x) : Z W.env (fun x ↦ f x (n x)) :=
  (tabGet (E:=Codec.signed) (deflt:=0)
    (f:=fun x (i : Fin (p x)) ↦ f x i.val) g (fun x ↦ ⟨n x,hl x⟩) hi).view

theorem read (g : Packed W output (fun x ↦ result (p x) (n x) (addr x) (f x)))
    (hi : Num W.env t) (hl : ∀ x, t x < p x) :
    Z W.env (fun x ↦ value (addr x) (f x) (n x) (t x)) :=
  load (f:=fun x ↦ value (addr x) (f x) (n x)) (Packed.split g).2 hi hl

theorem start (hp : Num W.env p) :
    Writer W (fun x ↦ code.pack (state (p x) (addr x) (f x) 0)) (fun x ↦ 4*p x+1) := by
  have hw := Issued.tabulate (E:=Codec.signed)
    (f:=fun x (_ : Fin (p x)) ↦ (0:ℤ)) (t:=fun _ ↦ 1) FixedWidth.signed.measured hp
    (fun _ _ _ ↦ ⟨(Fields.single (Z.const 0)).writer.emit,
      Group.smallNatWord (Num.const 0) (p:=fun _ ↦ 0) (fun _ ↦ le_rfl)⟩)
  have he := hw.writer (((hp.add hp).add (Num.const 1)).eq (fun x ↦ (len (p x) (fun _ ↦ 0)).symm))
  exact he.eq (by intro x;simp only [state,row,value,range_zero,sum_empty];rfl)

theorem Inputs.plan (h : Inputs W p n addr f) :
    Patch.Plan W code n (fun x ↦ state (p x) (addr x) (f x)) := by
  refine ⟨h.count,fun x i _ ↦ (len ..).trans (len ..).symm,h.compact,?_⟩
  intro β U q i v hi hl g
  obtain ⟨hj,hz⟩ := h.step v hi hl
  have hy := load (f:=fun y ↦ value (addr (q y)) (f (q y)) (i y)) g hj
    (fun y ↦ h.valid _ _ (hl y))
  exact ⟨_,_,((v.number h.size).add hj).add (Num.const 1),hy.add hz,fun y ↦ replace _ (h.valid _ _ (hl y))⟩

theorem Inputs.run (h : Inputs W p n addr f) :
    Issued W (fun x ↦ output.pack (result (p x) (n x) (addr x) (f x)))
      (fun x ↦ cost (p x) (n x)) :=
  h.plan.issue (start h.size)

end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
