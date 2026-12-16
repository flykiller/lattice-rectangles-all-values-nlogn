import FastLedgerScope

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
namespace Spectrum
open Line.ZTransform

variable {R : α → Job}

theorem vectorWrite {A : α → Array VecZ} (hn : Num W.env n) (hs : ∀ x, (A x).size = n x)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < n (q y)) → V U.env (fun y ↦ load (A (q y)) (i y))) :
    Writer W (fun x ↦ Codec.vecList.pack (A x)) (fun x ↦ 4*n x+1) := by
  have hw : Writer W (fun x ↦ Codec.vecList.pack (A x)) (fun x ↦ 4*(A x).size+1) := by
    refine Writer.each (deflt:=0) (t:=fun _ ↦ 1) (A:=A) FixedWidth.vec
      (hn.eq fun x ↦ (hs x).symm) ?_
    intro β U q i v hi hl
    exact (Fields.vector (step v hi (fun y ↦ (hl y).trans_eq (hs _)))).writer
  exact hw.bound (fun x _ ↦ by rw [hs])

structure Access (W : World α) (R : α → Job) : Prop extends Scope W R where
  bits : Shift W.env (fun x ↦ (R x).bits)
  source : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (R (q y)).length) →
    V U.env (fun y ↦ load (R (q y)).input (i y))
  root : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
    Num U.env i → (∀ y, i y < (R (q y)).length) →
    V U.env (fun y ↦ ZTransform.phase (R (q y)).period (R (q y)).roots (i y))

theorem Access.extend (h : Access W R) (v : Extends U W q) : Access U (fun y ↦ R (q y)) :=
  ⟨h.toScope.extend v,v.scalar h.bits.val,fun u ↦ h.source (u.trans v),
    fun u ↦ h.root (u.trans v)⟩

theorem Access.start (h : Access W R) :
    Writer W (fun x ↦ Codec.vecList.pack ((R x).level 0))
      (fun x ↦ 4*(R x).length+1) := by
  refine vectorWrite h.length (fun x ↦ Job.count ..) ?_
  intro β U q i v hi hl
  exact (h.source v hi hl).eq fun y ↦ (Job.initial (hl y)).symm

end Spectrum
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
