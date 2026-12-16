import FastPrepAtlasProgram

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

namespace Atlas
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Sums.factor Sums.record page book

variable (w' p' : Bool)
noncomputable def bundle (N : ℕ) := World.join (Aux.tape N) (words w' p' N)

theorem aggregate {u v d f : ℕ} (a : u ≤ d*N) (b : v ≤ f*N) (hn : 1 ≤ N) :
    u+v+1 ≤ (d+f+1)*N := by
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  omega

theorem memory (hn : 2^32 ≤ N) : (bundle w' p' N).length ≤ (Aux.bound+scale+1)*N := by
  rw [bundle,World.join,List.length_cons,List.length_append]
  exact aggregate (Aux.space hn) (space w' p' hn) (by omega)

theorem combined (hn : Num W.env W.N) :
    Emits W (fun x ↦ bundle w' p' (W.N x)) (fun x ↦ (Aux.bound+scale+1)*W.N x) := by
  apply Emits.bound (t := fun x ↦ Aux.bound*W.N x+scale*W.N x+1)
    _ (fun x h ↦ aggregate le_rfl le_rfl (by omega))
  apply withOrders (ys := fun x ↦ words w' p' (W.N x)) hn
  intro β U q v h
  have hh := fullWriter w' p' h ((v.number hn).eq (fun _ ↦ (v.size _).symm))
  rw [show U.N = fun y ↦ W.N (q y) from funext v.size] at hh
  exact hh

theorem installed (l : X.Located n (fun x ↦ (bundle w' p' (X.N x)).length)) :
    X.Saves n (fun x ↦ bundle w' p' (X.N x)) (fun x ↦ (Aux.bound+scale+1)*X.N x) ∧
    Aux.Ready (X.written n (fun x ↦ bundle w' p' (X.N x))) ∧
    Packed (X.written n (fun x ↦ bundle w' p' (X.N x))) Codec.boxes
      (fun x ↦ (queryTree w' p' (X.N x)).boxes) := by
  have t := Emits.install (e := Aux.layout.pair Codec.boxes)
    (a' := fun x ↦ (Aux.all (X.N x),(queryTree w' p' (X.N x)).boxes))
    (combined w' p' (X.beforeInput n)) l
      (Limited.ofFamily (Aux.family.pair (BSize.boxes w' p')) _)
  exact ⟨t.1,t.2.split⟩

end Atlas
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
