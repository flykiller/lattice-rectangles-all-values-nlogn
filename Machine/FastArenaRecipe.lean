import FastArenaLayout

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc World SeriesWork Cells.Setup.Frame
namespace Arena
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}


/-- A fixed sequence of stages. Earlier stages are available to later ones
    from their existing addresses in the same machine memory. -/
structure Recipe (e : Codec ℕ) : Prop where
  bound : Tapes.Bound e
  make : ∀ {α : Type} {W : World α}, Cubes.Grid W → Tapes.Makes W e

theorem Recipe.next (h : Recipe d) (b : Tapes.Bound e)
    (step : ∀ {β : Type} {U : World β}, Cubes.Grid U → Tapes.Present U d → Tapes.Makes U e) :
    Recipe (d.both e) :=
  ⟨h.bound.both b,fun g ↦ (h.make g).join h.bound.measured
    (fun v present ↦ step (g.extend v) present)⟩

theorem Recipe.independent (h : Recipe d) (k : Recipe e) : Recipe (d.both e) :=
  h.next k.bound (fun g _ ↦ k.make g)

theorem initial : Recipe Assembly.whole :=
  ⟨Assembly.wholeBound,fun g ↦ Assembly.wholeMake g⟩

def store (X : Frame α) (e : Codec ℕ) :=
  X.after (fun x ↦ start (X.N x)) (fun x ↦ e.pack (X.N x))

theorem Room.written (h : Room X e) :
    (store X e).Contains (fun x ↦ start (X.N x)) (fun x ↦ e.pack (X.N x)) :=
  contains X _ _ h.position.low h.position.high

theorem Room.installed (h : Room X e) (b : Tapes.Bound e) :
    Tapes.Present (store X e).world e :=
  ⟨_,h.written.span (Relocate.destination _) (Limited.ofFamily b.digits X.world).widths⟩

theorem Room.place (h : Room X e) (b : Recipe e) (r : X.HasRoot) :
    X.Builds (store X e).data (fun x ↦ X.N x*precision (X.N x)) := by
  let n := fun x ↦ start (X.N x)
  have g : Cubes.Grid (X.before n) := ⟨X.beforeInput n,r.atDirectory (fun _ _ ↦ le_rfl)⟩
  exact Emits.save (b.make g) h.position (Limited.ofFamily b.bound.digits _)

theorem Room.extend (h : Room X e) :
    Extends (store X e).world (X.before (fun x ↦ start (X.N x))) id := by
  have v := writtenBefore X (fun x ↦ start (X.N x)) (fun x ↦ e.pack (X.N x))
  exact (includeBefore (X := store X e) (n := fun x ↦ endAt e (X.N x))
    (fun x hx ↦ h x ⟨hx.large,hx.room⟩)).trans v

theorem Room.grid (h : Room X e) (r : X.HasRoot) : Cubes.Grid (store X e).world :=
  (show Cubes.Grid (X.before (fun x ↦ start (X.N x))) from
    ⟨X.beforeInput _,r.atDirectory (fun _ _ ↦ le_rfl)⟩).extend h.extend

theorem split (h : Tapes.Present W (d.both e)) :
    Tapes.Present W d ∧ Tapes.Present W e := h.split

end Arena
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
