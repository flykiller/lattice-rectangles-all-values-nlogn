import FastPrepFieldCoords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

variable {ι : Type} {E : α → ι → ℤ} {v' : α → Series.Fraction} {p' : α → VecZ}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Catalogue.arrange Direction.store Direction.table
namespace Components

end Components
namespace Params
open Components
attribute [local irreducible] Build.code

theorem field (h : Params W z k') (a : V W.env p') (l r : ℕ) (g : Array ℕ)
    (t : Fin (Build.numFields r l)) :
    F W.env (fun x ↦ Catalogue.field l r (W.N x) g (z x) (k' x) t (p' x)) := by
  have v := h.value a
  have w := Components.coord (a' := fun x ↦ (z x).2) h.grid.b a.im
  unfold Catalogue.field
  generalize (Build.code r l).symm t = s
  rcases s with ⟨b,⟨e,i,j⟩|⟨i,j,k⟩⟩
  · have m := Components.masked h.grid.input v a b
    have d := Components.rounded h.grid.input (Components.power v (e.val+1+i.val)) l (g.getD e.val 0)
    exact (m.product d).product (Components.power w (i.val-j.val))
  · have m := Components.masked h.grid.input v a b
    exact (m.product (Components.power v (i.val-j.val))).product (Components.power w (j.val-k.val))

theorem increment (h : Params W z k') (a : V W.env p') (j : Fin (Build.numFields Build.Q Build.D)) :
    V W.env (fun x ↦ Catalogue.encodeQ (Words.boxBits (W.N x))
      (Catalogue.field Build.D Build.Q (W.N x) (Catalogue.weights Build.D Build.Q)
        (z x) (k' x) j (p' x))) :=
  Components.encoded (Components.boxUnit h.grid.input) (h.field a _ _ _ j)

end Params
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
