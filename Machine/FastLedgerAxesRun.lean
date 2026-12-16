import FastLedgerAxesBudget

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
namespace Axes
open Line.ZTransform
variable {d' e' r l b H A u v z : ℕ} {dir : Bool}
open Strand
variable {S : α → Shape} {B : α → Task} {R : α → Layer} {b' : α → ℕ}

def completed (d : Bool) : Codec Task := (Layers.bundle memory).via
    fun B ↦ (B.steps,layers B d B.steps,layers B d B.steps)

theorem measured (dir : Bool) : Measured (completed dir) :=
  Measured.via (Layers.measure (F:=memory) measureMemory) _

theorem length (B : Task) (dir : Bool) :
    ((completed dir).pack B).length = 714*B.span+21 := by
  change ((Layers.bundle memory).pack (B.steps,layers B dir B.steps,layers B dir B.steps)).length = _
  rw [Layers.bundleWidth,space]
  omega

theorem result (dir : Bool) (g : Packed W (completed dir) B) :
    Packed W Codec.vecList (fun x ↦ (B x).output dir) := by
  have hh : Packed W memory (fun x ↦ layers (B x) dir (B x).steps) :=
    Layers.read (size:=fun x ↦ (B x).steps) (A:=fun x ↦ layers (B x) dir) g
  have hu : Packed W tape (fun x ↦ packet (B x).span ((B x).layer dir (B x).steps)) :=
    hh.split.2
  exact hu.split.2.split.2

theorem Given.execute (h : Given W B) (dir : Bool)
    (u : Live W (fun x ↦ (B x).span) (fun x ↦ (B x).start)) :
    Issued W (fun x ↦ (completed dir).pack (B x)) (fun x ↦ budget (precision (W.N x)) (B x)) := by
  have hw : Writer W (fun x ↦ memory.pack (layers (B x) dir 0))
      (fun x ↦ initialTime (B x).span) := Temp.start h.scratch (u.write h.size)
  have hl := h.limit (n:=fun x ↦ (B x).steps) dir (fun _ ↦ le_rfl)
  have ht := Group.smallNatWord h.steps (p:=fun x ↦ (B x).steps) (fun _ ↦ le_rfl)
  refine ⟨((h.plan dir).output hw.emit).emit.bound ?_,
    Spectrum.mergeBound ht (Spectrum.mergeBound hl hl)⟩
  exact fun x _ ↦ (fullTime (B x) _ dir).le

theorem overall {B : Task} (h : 0 < B.span) (hL : Nat.log 2 B.span ≤ L)
    (hC : B.steps ≤ L+1) (hP : L ≤ N) (hn : 0 < N) : budget N B ≤ 8000*(B.span*N) := by
  have hh := (depth (u:=B.shape) h).trans (Nat.mul_le_mul_left 4 (hL.trans hP))
  have hs : setup B.shape ≤ B.span := (shared (u:=B.shape) h).1
  have hc : B.steps ≤ 2*N := by omega
  rw [budget]
  nlinarith only [Nat.mul_le_mul_right N hs,Nat.mul_le_mul_left B.span hh,
    Nat.mul_le_mul_left B.span hc,Nat.le_mul_of_pos_right B.span hn,
    Nat.le_mul_of_pos_left N h,hc,hn]

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
