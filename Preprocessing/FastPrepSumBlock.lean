import FastPrepSumStream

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

attribute [local irreducible] Catalogue.marked Catalogue.arrange
namespace Sums

variable {key : Key}

noncomputable def record (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :=
  Catalogue.block Build.D Build.Q (Words.boxBits N) N
    (Catalogue.weights Build.D Build.Q) s key (u,flip)

def source (s : Build.Shape) (u : VecZ) (flip : Bool) :=
  Catalogue.arrange (2^s.1) (2^s.2) (u,flip)

noncomputable def termFor (N : ℕ) (s : Build.Shape) (key : Key) (j : Fin (numFields Build.Q Build.D)) :=
  Catalogue.encodeQ (Words.boxBits N) ∘
    Catalogue.field Build.D Build.Q N (Catalogue.weights Build.D Build.Q) s key j

noncomputable def totals (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :=
  Array.ofFn (fun j ↦ row (termFor N s key j) (source s u flip))

noncomputable def payload (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :=
  (Codec.vec.plane 0).pack (totals N s key u flip)

theorem packed (N : ℕ) (s : Build.Shape) (key : Key) (u : VecZ) (flip : Bool) :
    Codec.block.pack (record N s key u flip) =
    World.join (Ranks.rankCodec.pack (Ranks.counts (Catalogue.marked N s key) (source s u flip)))
      (World.join
        (Codec.vecList.pack (Ranks.kept (Catalogue.marked N s key) (source s u flip)))
        (payload N s key u flip)) := by
  change World.join (Ranks.rankCodec.pack
      (splitRow (Catalogue.marked N s key) (source s u flip) 0).out.1.toArray)
    (World.join (Codec.vecList.pack
      (splitRow (Catalogue.marked N s key) (source s u flip) 0).out.2.toArray)
      (payload N s key u flip)) = _
  rw [(splitSpec _ _ _).1,(splitSpec _ _ _).2.1]
  rfl

end Sums
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
