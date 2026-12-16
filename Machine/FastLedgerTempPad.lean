import FastLedgerTemp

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
namespace Temp
variable {xs ys zs : α → List ℤ} {r b : α → ℕ}
variable {F : Codec γ} {f : α → γ}
open Group.Patch

def blank (k : ℕ) := Group.Patch.row k (fun _ ↦ 0)
def reserve (F : Codec γ) := F.pair (F.pair code)
def desk (F : Codec γ) (k : ℕ) (u : γ) := (u,u,blank (k-(F.pack u).length))

theorem measure (F : Codec γ) : Measured (reserve F) :=
  Measured.pair (Measured.pair Group.Patch.measure _) _

theorem blankLength (k : ℕ) : (Group.Patch.code.pack (blank k)).length = k+k+1 := len .. 

theorem footprint (F : Codec γ) (k : ℕ) (u : γ) (h : (F.pack u).length ≤ k) :
    ((reserve F).pack (desk F k u)).length = (Group.Patch.code.pack (blank (k+1))).length := by
  simp only [reserve,desk,Codec.pairLength,blankLength];omega

theorem zeros (hb : Num W.env b) :
    Issued W (fun x ↦ Group.Patch.code.pack (blank (b x))) (fun x ↦ 4*b x+1) :=
  Issued.tabulate (E:=Codec.unsigned) (f:=fun x (_ : Fin (b x)) ↦ 0)
    (t:=fun _ ↦ 1) FixedWidth.unsigned.measured hb
    (fun _ _ _ ↦ ⟨(Fields.single (Z.const 0)).writer.emit,
      Group.smallNatWord (Num.const 0) (fun _ ↦ le_rfl)⟩)

theorem pad (h : Issued W (fun x ↦ F.pack (f x)) t) (m : Measured F) (hb : Num W.env b) :
    Issued W (fun x ↦ (reserve F).pack (desk F (b x) (f x))) (fun x ↦ 2*t x+4*b x+3) := by
  let u := fun x ↦ b x-(F.pack (f x)).length
  have hw : Issued W (fun x ↦ (reserve F).pack (desk F (b x) (f x)))
      (fun x ↦ t x+(t x+(4*u x+1)+1)+1) := by
    refine Issued.next (F:=F) (f:=f)
      (ys:=fun x ↦ World.join (F.pack (f x)) (Group.Patch.code.pack (blank (u x))))
      (r:=fun x ↦ t x+(4*u x+1)+1) h m ?_
    intro β U q v a
    have hu := (v.number hb).sub (a.measure m)
    refine Issued.next (F:=F) (f:=fun y ↦ f (q y))
      (ys:=fun y ↦ Group.Patch.code.pack (blank (u (q y)))) (r:=fun y ↦ 4*u (q y)+1)
      (h.extend v) m ?_
    exact fun w _ ↦ zeros (w.number hu)
  exact hw.bound (fun x _ ↦ by unfold u;omega)

end Temp
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
