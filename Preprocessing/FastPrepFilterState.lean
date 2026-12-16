import FastPrepRankRead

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

theorem enough (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) :
    rank pick xs i ≤ (kept pick xs).size := by
  rw [rank,kept,List.size_toArray]
  conv => rhs; rw [← List.take_append_drop i xs,List.filter_append,List.length_append]
  exact Nat.le_add_right _ _

def cursor (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) : Image :=
  Function.update (V.arrayState k Codec.vec (kept pick xs) (rank pick xs i)) k (i:ℤ)

def linkAt (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) := k+1+rank pick xs i

def linked (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) : Image :=
  Function.update (cursor V k pick xs i) (linkAt k pick xs i) (↑(rank pick xs i * 2):ℤ)

def place (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) :=
  k+1+(kept pick xs).size+rank pick xs i*2

def added (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) : Image :=
  (linked V k pick xs i).fill (place k pick xs i) (Codec.vec.pack (point xs i))

theorem cursorAt (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) :
    cursor V k pick xs i k = (i:ℤ) := Function.update_self ..

theorem linkedAt (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) :
    linked V k pick xs i k = (i:ℤ) := by
  rw [linked,linkAt,Function.update_of_ne (by omega : k ≠ k+1+rank pick xs i),cursorAt]

theorem addedAt (V : Image) (k : ℕ) (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) :
    added V k pick xs i k = (i:ℤ) := by
  rw [added,Image.outside _ _ _ (Or.inl (by unfold place; omega)),linkedAt]

theorem skip (V : Image) (k : ℕ) (hi : i < xs.length) (h : ¬pick (point xs i)) :
    Function.update (cursor V k pick xs i) k (↑(i+1):ℤ) = cursor V k pick xs (i+1) := by
  rw [cursor,Function.update_idem,cursor,next _ hi,ite_eq_right h]

theorem push (V : Image) (k : ℕ) (hi : i < xs.length) (h : pick (point xs i)) :
    Function.update (added V k pick xs i) k (↑(i+1):ℤ) = cursor V k pick xs (i+1) := by
  obtain ⟨hl,hh⟩ := selected hi h
  let j : Fin (kept pick xs).size := ⟨rank pick xs i,hl⟩
  have he : (kept pick xs)[j.val] = point xs i := (getAt hl _).symm.trans hh
  have ho := FixedWidth.vec.offset (kept pick xs) hl.le
  rw [added,linked,cursor,linkAt,Function.update_comm (by omega : k ≠ k+1+rank pick xs i),
    ← Image.patch _ _ _ (by unfold place; omega),Function.update_idem,place,← ho,← he]
  change Function.update (V.added k Codec.vec (kept pick xs) j) _ _ = _
  rw [Image.addedEq,Function.update_idem,cursor,next _ hi,ite_eq_left h,
    Image.arrayState,Function.update_idem]

end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
