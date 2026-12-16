import FastPrepLeafUnits

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 150000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Leaves
open Nodal (orders)
variable {l : ℕ} {a' i' j' k' : α → ℕ} {P' : α → LeafKey}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ WidthProof.factor
  LeafBank.values LeafBank.stored LeafBank.material LeafBank.expCode LeafBank.scaleDepth

variable {z : α → VecZ}

theorem vector (hv : V W.env z) : Generator W (fun x ↦ Series.vector (z x)) :=
  ⟨number hv.bound,fun _ hb ↦ ⟨(scalar hv.re).mul hb.val,(scalar hv.im).mul hb.val⟩⟩

theorem unscale (g : Cubes.Grid W) (hv : V W.env z) :
    Generator W (fun x ↦ LeafBank.unscale (W.N x) (z x)) :=
  (vector hv).divide (number (mesh g))

theorem center (g : Data W P') (hi : Num W.env i') :
    Generator W (fun x ↦ LeafBank.center (W.N x) (P' x) (i' x)) := by
  have t := (Generator.num (number hi)).divide (number (side g.toGrid))
  have a := (unscale g.toGrid g.left).add ((unscale g.toGrid g.right).mul t)
  exact a.sub (Algebraic.integer (scalar (lift g hi)))

theorem position (g : Data W P') (hi : Num W.env i') (t : Fin orders) :
    Generator W (fun x ↦ LeafBank.position orders (W.N x) (P' x) (i' x) t.val) := by
  have r := phase (W := W) (Num.const orders) (Num.const t.val) (fun _ ↦ Fixed.sizePos)
  have f := ((Generator.num (Num.const 2)).divide (number (mesh g.toGrid))).mul r
  exact ((Generator.pi W).mul ((center g hi).add f)).mul (Generator.imag W)

theorem kernel (g : Data W P') (hi : Num W.env i') (hb : ∀ x, i' x ≤ leafM (W.N x))
    (t : Fin orders) (w : Bool) :
    Generator W (fun x ↦ LeafBank.kernel orders (W.N x) w (P' x) (i' x) t.val) := by
  have z := (position g hi t).exponential
    (fun x ↦ LeafBank.positionGood (W.N x) (P' x) (i' x) t)
    (fun x ↦ WidthProof.leafDepth (g.large x) (g.keys x) (hb x) t)
  have q := (Num.const 1536).mul ((number (Scale.radius g.input)).pow 2)
  cases w
  · exact ((z.mul z).geom q).eq (by intro; simp only [LeafBank.kernel,Bool.false_eq_true,ite_false])
  · exact ((z.mul z).moment q).eq (by intro; simp only [LeafBank.kernel,ite_true])

theorem values (g : Data W P') (hi : Num W.env i') (hb : ∀ x, i' x ≤ leafM (W.N x))
    (t : Fin orders) (w : Bool) :
    V (env W) (fun x ↦ LeafBank.values (W.N x) w (P' x) (i' x) t.val) := by
  have b := inWidth g.toGrid
  apply ((kernel g hi hb t w).probe b (b.add (Shift.const 16))).eq
  intro x
  simp only [LeafBank.values,LeafBank.compute,LeafBank.checked]

end Leaves
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
