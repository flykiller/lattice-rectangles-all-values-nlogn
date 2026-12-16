import FastPrepEmitPacked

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


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

namespace Ranks
variable {xs : List VecZ} {pick : VecZ → Bool}
variable {src : α → List VecZ} {keep : α → VecZ → Bool}

theorem Index.filtered (h : Index W src keep) :
    Writer W (fun x ↦ Codec.vecList.pack (out src keep x))
      (fun x ↦ 3*(src x).length+1) := by
  refine ⟨(arrLenNum h.total (Num.const 2)).eq
    (fun x ↦ (FixedWidth.vec.length _).symm),?_⟩
  intro β Y q p v l
  have ht := h.extend v
  have pass : Pass Y p (fun y ↦ src (q y)) (fun y ↦ keep (q y)) := ⟨⟨l,ht.total⟩,ht⟩
  exact pass.writeAll

def ranked (src : α → List VecZ) (keep : α → VecZ → Bool) (ys : α → List ℤ) (x : α) :=
  World.join (rankCodec.pack (counts (keep x) (src x)))
    (World.join (Codec.vecList.pack (out src keep x)) (ys x))

def cost (l t : ℕ) := 5*(l+1)+1+(3*l+1+t+1)+1

theorem Source.emit {ys : α → List ℤ} (h : Source W src keep) (g : Emits W ys t) :
    Emits W (ranked src keep ys) (fun x ↦ cost (src x).length (t x)) := by
  apply Emits.joinPacked (a' := fun x ↦ counts (keep x) (src x)) (e := rankCodec)
    (ys := fun x ↦ World.join (Codec.vecList.pack (out src keep x)) (ys x))
    (r := fun x ↦ 3*(src x).length+1+t x+1)
    h.rankWriter.emit (Measured.array FixedWidth.unsigned.measured 0)
  intro β U q v p
  have ht : Index U (fun x ↦ src (q x)) (fun x ↦ keep (q x)) := ⟨h.extend v,p⟩
  exact Emits.joinRight ht.filtered (g.extend v)

end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
