import FastPrepOrderRead

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 122000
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

namespace Aux

theorem Ready.readPoints (r : Ready W) (h : Grid W z) (hu : V W.env u')
    (hs : ∀ x, u' x ∈ directions (2^(z x).1) (2^(z x).2)) (flip : Bool)
    (hi : Num W.env i') (ht : ∀ x, i' x < (2^(z x).1+1)*(2^(z x).2+1)) :
    V W.env (fun x ↦ (Catalogue.arrange (2^(z x).1) (2^(z x).2)
      (u' x,flip)).toArray.getD (i' x) 0) := by
  have t : Params W.env (fun x ↦ job (z x) (u' x)) := ⟨h.a,h.b,hu⟩
  exact Sorting.readPoint (flip := flip) t (r.points h hu hs flip).view hi ht

theorem Ready.readDirs (r : Ready W) (h : Grid W z) (hi : Num W.env i')
    (ht : ∀ x, i' x < (2^(z x).2+1)*(2*2^(z x).1+3)) :
    V W.env (fun x ↦ (Direction.table (2^(z x).1) (2^(z x).2)).getD (i' x) 0) := by
  have t : Params W.env (fun x ↦ job (z x) 0) := ⟨h.a,h.b,V.const 0⟩
  exact Sorting.readDirection t (r.direction h).view hi ht

def tape (N : ℕ) := layout.pack (all N)

theorem space (hn : 2^32 ≤ N) : (tape N).length ≤ bound*N :=
  (packed N).length.trans (totalBound hn)

theorem fullWriter (hn : Num W.env W.N) :
    Emits W (fun x ↦ tape (W.N x)) (fun x ↦ bound*W.N x) :=
  (writer hn).bound (fun _ hx ↦ totalBound hx)

theorem program (l : X.Located n (fun x ↦ (tape (X.N x)).length)) :
    X.Saves n (fun x ↦ tape (X.N x)) (fun x ↦ bound*X.N x) ∧
      Ready (X.written n (fun x ↦ tape (X.N x))) :=
  Emits.install (e := layout) (a' := fun x ↦ all (X.N x)) (fullWriter (X.beforeInput n)) l
    (Limited.ofFamily family _)

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
