import FastLedgerTempPad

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

def saved (b : ℕ) (ys : List ℤ) := World.join (Group.Patch.code.pack (blank (b+1))) ys
def price (b t r : ℕ) := 2*t+8*b+r+10

theorem savedLength (k : ℕ) (ys : List ℤ) : (saved k ys).length = 2*k+4+ys.length := by
  rw [saved,World.join,List.length_cons,List.length_append,blankLength];omega

theorem room (hb : Num W.env b) (hy : Num W.env (fun x ↦ (ys x).length)) :
    Num W.env (fun x ↦ (saved (b x) (ys x)).length) :=
  ((((Num.const 2).mul hb).add (Num.const 4)).add hy).eq (fun x ↦ (savedLength (b x) (ys x)).symm)

theorem limited (hb : Num W.env b) (hy : Limited W ys) :
    Limited W (fun x ↦ saved (b x) (ys x)) :=
  Spectrum.mergeBound (zeros (hb.add (Num.const 1))).small hy

theorem zeroWriter (hb : Num W.env b) :
    Writer W (fun x ↦ Group.Patch.code.pack (blank (b x))) (fun x ↦ 4*b x+1) :=
  (zeros hb).writer (((hb.add hb).add (Num.const 1)).eq (fun x ↦ (blankLength (b x)).symm))

theorem start (hb : Num W.env b) (hw : Writer W ys t) :
    Writer W (fun x ↦ saved (b x) (ys x)) (fun x ↦ 4*(b x+1)+1+t x+1) :=
  (zeroWriter (hb.add (Num.const 1))).join hw

theorem localize (hb : Num W.env b) (hl : ∀ x, (F.pack (f x)).length ≤ b x)
    (hy : Num W.env (fun x ↦ (ys x).length))
    (h : Issued W (fun x ↦ F.pack (f x)) t) (m : Measured F)
    (step : ∀ {β : Type} {U : World β} {q : β → α}, Extends U W q →
      Packed U F (fun y ↦ f (q y)) → Issued U (fun y ↦ ys (q y)) (fun y ↦ r (q y))) :
    Issued W (fun x ↦ saved (b x) (ys x)) (fun x ↦ price (b x) (t x) (r x)) := by
  let xs := fun x ↦ (reserve F).pack (desk F (b x) (f x))
  have g : Issued W (fun x ↦ World.join (xs x) (ys x)) (fun x ↦ 2*t x+4*b x+3+r x+1) :=
    Issued.next (F:=reserve F) (f:=fun x ↦ desk F (b x) (f x)) (ys:=ys) (r:=r)
      (pad h m hb) (measure F) (fun v a ↦ step v a.split.1)
  have he (x : α) : (xs x).length = (Group.Patch.code.pack (blank (b x+1))).length :=
    footprint F _ _ (hl x)
  have hw := g.writer ((room hb hy).eq (fun x ↦ by
    rw [saved,World.join,World.join,List.length_cons,List.length_cons,List.length_append,
      List.length_append,he]))
  have v : Extends (Issued.prefixAt W (fun x ↦ F.pack (f x))) W id :=
    ⟨fun _ ↦ rfl,fun a ↦ a.1⟩
  refine ⟨(clear hw (zeroWriter (hb.add (Num.const 1))) he).emit.bound ?_,
    limited hb (step v (Issued.received h.small)).small⟩
  intro x _
  rw [price];omega

end Temp
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
