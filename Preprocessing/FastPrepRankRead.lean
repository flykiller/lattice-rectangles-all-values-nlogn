import FastPrepRankStream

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

def rankCodec := Codec.unsigned.array 0

structure Index (W : World α) (src : α → List VecZ) (keep : α → VecZ → Bool) : Prop
    extends Source W src keep where
  ranks : Packed W rankCodec (fun x ↦ counts (keep x) (src x))

namespace Index

theorem extend (h : Index W src keep) (v : Extends U W q) :
    Index U (fun y ↦ src (q y)) (fun y ↦ keep (q y)) :=
  ⟨h.toSource.extend v,h.ranks.extend v⟩

theorem value (h : Index W src keep) (hi : Num W.env i')
    (hh : ∀ x, i' x ≤ (src x).length) :
    Num W.env (fun x ↦ rank (keep x) (src x) (i' x)) := by
  have ht : Num W.env (fun x ↦ (counts (keep x) (src x)).getD (i' x) 0) :=
    h.ranks.view.getD hi 0
  exact ht.eq (fun x ↦ read _ (hh x))

theorem total (h : Index W src keep) :
    Num W.env (fun x ↦ (kept (keep x) (src x)).size) :=
  (h.value h.length (fun _ ↦ le_rfl)).eq (fun _ ↦ finish ..)

end Index

theorem Source.installed (h : Source (X.before n) src keep)
    (l : X.Located n (fun x ↦ (rankCodec.pack (counts (keep x) (src x))).length))
    (hl : Limited (X.before n) (fun x ↦ rankCodec.pack (counts (keep x) (src x)))) :
    let a := fun x ↦ rankCodec.pack (counts (keep x) (src x))
    X.Saves n a (fun x ↦ 5*((src x).length+1)+1) ∧ Index (X.written n a) src keep :=
  ⟨h.rankWriter.save l,h.extend (X.writtenBefore n _),⟨_,l.writtenSpan hl.widths⟩⟩

end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
