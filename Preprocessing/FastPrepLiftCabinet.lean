import FastPrepLiftTier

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


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {l₀ : ℕ}

def cabinet := shelf.pair (shelf.pair shelf)

noncomputable def guides (N : ℕ) := (catalog 2 N,catalog 3 N,catalog 4 N)

theorem guideBound : BSize.Family cabinet guides :=
  (catalogBound (i := 2) le_rfl (by decide)).pair
    ((catalogBound (i := 3) (by decide) (by decide)).pair
      (catalogBound (i := 4) (by decide) le_rfl))

theorem guideMeasure : Measured cabinet :=
  Measured.pair (Measured.pair measured shelf) shelf

def guideLimit := 3*(3*(51*393216+3)+2)+2

theorem guideSize (hn : 2^32 ≤ N) : (cabinet.pack (guides N)).length ≤ guideLimit*N := by
  have := catalogSize (i := 2) hn le_rfl
  have := catalogSize (i := 3) hn (by decide)
  have := catalogSize (i := 4) hn (by decide)
  simp only [cabinet,guides,guideLimit,Codec.pairLength]
  omega

theorem catalogWriter (h : Cubes.Grid W) (r : Pages.Aux.Ready W) (hi : 2 ≤ i) :
    Emits W (fun x ↦ shelf.pack (catalog i (W.N x))) (fun x ↦ W.N x*precision (W.N x)) := by
  apply Emits.onLarge
  have v : Extends (big W) W Subtype.val := ⟨fun _ ↦ rfl,fun x ↦ x⟩
  exact allBooks (sizes (h.extend v) (fun x ↦ x.property) hi) (r.extend v)
    (fun x ↦ totalSlots x.property hi)

theorem guideWriter (h : Cubes.Grid W) (r : Pages.Aux.Ready W) :
    Emits W (fun x ↦ cabinet.pack (guides (W.N x))) (fun x ↦ W.N x*precision (W.N x)) := by
  let z := fun i x ↦ catalog i (W.N x)
  have t := Emits.join (e := shelf) (a' := z 2) (catalogWriter h r le_rfl) measured
    (Emits.join (e := shelf) (a' := z 3) (catalogWriter h r (by decide)) measured
      (catalogWriter (i := 4) h r (by decide)))
  apply t.rescale 5
  intro x hn
  have := Nat.le_mul_of_pos_right (W.N x) (precisionPos (W.N x))
  omega

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
