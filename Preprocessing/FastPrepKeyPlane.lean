import FastPrepKeyRows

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

variable {s : Build.Shape} {u : VecZ} {flip : Bool}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Direction.store Direction.table

variable {key : Key}
attribute [local irreducible] Catalogue.marked Catalogue.arrange Build.code
  Sums.record Sums.budget
namespace Atlas

def rx (N : ℕ) := wideRealZ * Line.rad N^2 * fineZ N
def ry (N : ℕ) := wideZ globalCap * (precision N+1) * fineZ N

def planeTime (N t : ℕ) := arrTime (axisCount (rx N)) (arrTime (axisCount (ry N)) t)

theorem xRadius (hn : Num W.env W.N) : Num W.env (fun x ↦ rx (W.N x)) :=
  ((Num.const wideRealZ).mul ((Scale.radius hn).pow 2)).mul (Scale.factor hn)

theorem yRadius (hn : Num W.env W.N) : Num W.env (fun x ↦ ry (W.N x)) :=
  ((Num.const (wideZ globalCap)).mul ((Scale.precisionAt hn).add (Num.const 1))).mul
    (Scale.factor hn)

theorem plane {f' : α → VecZ → γ} (hn : Num W.env W.N) (hm : Measured e) (y₀ : γ)
    (step : ∀ {β : Type} {U : World β} {q : β → α} {i : β → VecZ}, Extends U W q →
      V U.env i → (∀ y, i y ∈ alphabetZ (W.N (q y)) globalCap) →
      Emits U (fun y ↦ e.pack (f' (q y) (i y))) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ (e.plane y₀).pack (writePlane (W.N x) globalCap (f' x)))
      (fun x ↦ planeTime (W.N x) (t x)) := by
  unfold writePlane planeTime
  apply Emits.axis (hm.array y₀) (xRadius hn)
  intro β U q i v hi ht
  apply Emits.axis hm (v.number (yRadius hn))
  intro δ V' r j u hj hu
  apply step (u.trans v) (i := fun x ↦ (i (r x),j x)) ⟨u.scalar hi,hj⟩
  exact fun x ↦ Finset.mem_product.mpr ⟨ht _,hu x⟩

theorem planeSize {f' : VecZ → γ} (y₀ : γ)
    (h : ∀ i ∈ alphabetZ N globalCap, (e.pack (f' i)).length ≤ K) :
    ((e.plane y₀).pack (writePlane N globalCap f')).length ≤ planeTime N K := by
  refine le_trans (axisSize (e := e.array y₀) (K := arrTime (axisCount (ry N)) K) ?_)
    (sizeLeTime ..)
  intro i hi
  refine le_trans (axisSize (e := e) (K := K) ?_) (sizeLeTime ..)
  exact fun j hj ↦ h (i,j) (Finset.mem_product.mpr ⟨hi,hj⟩)

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
