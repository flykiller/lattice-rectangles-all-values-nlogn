import FastLedgerAxesWidth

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

def scratch (L : ℕ) := 177*L
def stored (L : ℕ) (R : Layer) := (Temp.blank (scratch L+1),packet L R)
def memory := Group.Patch.code.pair tape
def layers (B : Task) (dir : Bool) (j : ℕ) := stored B.span (B.layer dir j)

theorem measureMemory : Measured memory := Measured.pair measure _

theorem usage (L : ℕ) (R : Layer) : (memory.pack (stored L R)).length = 357*L+9 := by
  change (Temp.saved _ (tape.pack (packet L R))).length = _
  rw [Temp.savedLength,words,scratch];omega

theorem space (B : Task) (dir : Bool) (j : ℕ) :
    (memory.pack (layers B dir j)).length = 357*B.span+9 := usage ..

theorem Given.scratch (h : Given W B) : Num W.env (fun x ↦ Axes.scratch (B x).span) :=
  (Num.const 177).mul h.size

theorem Given.limit (h : Given W B) (dir : Bool) (hj : ∀ x, n x ≤ (B x).steps) :
    Limited W (fun x ↦ memory.pack (layers (B x) dir (n x))) :=
  Temp.limited h.scratch (h.packet dir hj)

theorem Given.compact (h : Given W B) (dir : Bool) :
    ∃ c, ∀ x, 2^32 ≤ W.N x → ∀ j ≤ (B x).steps,
      Enclosed (2^(c*precision (W.N x))) (memory.pack (layers (B x) dir j)) := by
  let I := {p : α × ℕ // p.2 ≤ (B p.1).steps}
  let q : I → α := fun y ↦ y.val.1
  let i : I → ℕ := fun y ↦ y.val.2
  obtain ⟨c,hc⟩ := (h.extend (Estimate.over W q i)).limit (n:=i) dir (fun y ↦ y.property)
  exact ⟨c,fun x hx j hj ↦ hc ⟨(x,j),hj⟩ hx⟩

end Axes
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
