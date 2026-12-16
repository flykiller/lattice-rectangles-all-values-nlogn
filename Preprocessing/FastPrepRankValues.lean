import FastPrepFieldTerm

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

def rank (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) := ((xs.take i).filter pick).length
def point (xs : List VecZ) (i : ℕ) := xs.toArray.getD i 0
def counts (pick : VecZ → Bool) (xs : List VecZ) := (Nodal.counts pick xs).toArray
def kept (pick : VecZ → Bool) (xs : List VecZ) := (xs.filter pick).toArray

theorem fold (pick : VecZ → Bool) (xs : List VecZ) (a : ℕ) :
    xs.foldl (fun j x ↦ if pick x then j+1 else j) a = a+(xs.filter pick).length := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    cases h : pick x <;> simp only [List.foldl_cons,h,Bool.false_eq_true,ite_true,ite_false,
      ih,List.filter_cons,List.length_cons]
    omega

theorem size (pick : VecZ → Bool) (xs : List VecZ) :
    (counts pick xs).size = xs.length+1 := by
  rw [counts,Nodal.counts,List.size_toArray,List.length_scanl]

theorem read (pick : VecZ → Bool) (hi : i ≤ xs.length) :
    (counts pick xs).getD i 0 = rank pick xs i := by
  have hh : i < (Nodal.counts pick xs).length := by rw [Nodal.counts,List.length_scanl]; omega
  rw [counts,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem hh,
    Option.getD_some]
  simp only [Nodal.counts,List.getElem_scanl,fold,Nat.zero_add,rank]

theorem zero (pick : VecZ → Bool) (xs : List VecZ) : rank pick xs 0 = 0 := rfl

theorem finish (pick : VecZ → Bool) (xs : List VecZ) :
    rank pick xs xs.length = (kept pick xs).size := by
  rw [rank,List.take_length,kept,List.size_toArray]

theorem shorter (pick : VecZ → Bool) (xs : List VecZ) : (kept pick xs).size ≤ xs.length := by
  rw [kept,List.size_toArray]
  exact List.length_filter_le ..

theorem bound (pick : VecZ → Bool) (xs : List VecZ) (i : ℕ) : rank pick xs i ≤ i := by
  apply (List.length_filter_le ..).trans
  rw [List.length_take]
  exact min_le_left _ _

theorem pointEq (hi : i < xs.length) : point xs i = xs[i] := by
  rw [point,Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem hi,
    Option.getD_some]

theorem next (pick : VecZ → Bool) (hi : i < xs.length) :
    rank pick xs (i+1) =
      if pick (point xs i) then rank pick xs i+1 else rank pick xs i := by
  rw [pointEq hi,rank,rank,List.take_succ_eq_append_getElem hi,List.filter_append,
    List.length_append]
  cases h : pick xs[i] <;> simp [h]

theorem selected (hi : i < xs.length) (h : pick (point xs i)) :
    rank pick xs i < (kept pick xs).size ∧
    (kept pick xs).getD (rank pick xs i) 0 = point xs i := by
  rw [pointEq hi] at h ⊢
  have he : xs.filter pick = (xs.take i).filter pick ++ xs[i]::(xs.drop (i+1)).filter pick := by
    conv => lhs; rw [← List.take_append_drop i xs,List.drop_eq_getElem_cons hi,List.filter_append,
      List.filter_cons,ite_eq_left h]
  rw [kept,rank,List.size_toArray,Array.getD_eq_getD_getElem?,List.getElem?_toArray,he,
    List.getElem?_append_right le_rfl,Nat.sub_self,List.length_append,List.length_cons]
  exact ⟨by omega,rfl⟩

end Ranks
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
