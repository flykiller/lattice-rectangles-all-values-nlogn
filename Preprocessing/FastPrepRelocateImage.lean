import FastPrepRelocateMove

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Relocate
open Cells.Setup.Frame Directory Assembly

noncomputable def initial (X : Frame α) :=
  X.after (fun x ↦ divisionSpace (X.N x)) (fun x ↦ Assembly.whole.pack (X.N x))

noncomputable def image (X : Frame α) := finalFrame (initial X)

def Room (X : Frame α) := ∀ x, X.Sound x → limit (X.N x) ≤ X.space x

theorem Room.position (h : Room X) :
    X.Located (fun x ↦ divisionSpace (X.N x)) (fun x ↦ (Assembly.whole.pack (X.N x)).length) :=
  ⟨fun x _ ↦ (Nat.le_add_right _ _).trans (baseBelow (X.N x)),h,
    ((Num.const 3).mul (X.beforeInput _)).add (Num.const 2)⟩

theorem Room.stored (h : Room X) : AtStart (initial X) :=
  contains X _ _ h.position.low h.position.high

theorem Room.place (h : Room X) (r : X.HasRoot) :
    X.Builds (initial X).data (fun x ↦ X.N x*precision (X.N x)) := by
  let n := fun x ↦ divisionSpace (X.N x)
  have g : Cubes.Grid (X.before n) := ⟨X.beforeInput n,r.atDirectory (fun _ _ ↦ le_rfl)⟩
  exact Emits.save (Assembly.wholeMake g) h.position (Limited.ofFamily wholeBound.digits _)

theorem Room.build (h : Room X) (r : X.HasRoot) :
    X.Builds (image X).data (fun x ↦ X.N x*precision (X.N x)) ∧ (image X).Installed :=
  ⟨(h.place r).next h.stored.efficient,h.stored.move.2⟩

theorem Room.valid (h : Room X) (hx : X.Sound x)
    (hr : Ready (X.space x) (X.N x) s M) (hm : (image X).Matches x M) :
    Directory.Valid (X.space x) (X.N x) M :=
  h.stored.move.2.valid (x := x) ⟨hx.large,hx.room⟩ hr hm

end Relocate
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
