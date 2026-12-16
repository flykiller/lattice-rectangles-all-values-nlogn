import FastLedgerDuplicate
import FastPrepBufferImage

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Layers
variable {xs ys : α → List ℤ} {idx size : α → ℕ}

def pair (j : ℕ) (u : List ℤ) := World.join [(j:ℤ)] (World.join u u)
def front (j : ℕ) (u : List ℤ) := [1,(j:ℤ)] ++ ((u.length:ℤ)::u)
def tailAt (n : α → ℕ) (xs : α → List ℤ) (x : α) := n x+3+(xs x).length
def part (n : α → ℕ) (x : α) := n x+2
def clock (n : α → ℕ) (x : α) := n x+1

theorem sizeEq (j : ℕ) (u : List ℤ) : (pair j u).length = 3+u.length+u.length := by
  simp only [pair,World.join,List.length_cons,List.length_append,List.length_nil];omega

theorem frontEq (j : ℕ) (u : List ℤ) : pair j u = front j u ++ u := rfl
theorem frontLen (j : ℕ) (u : List ℤ) : (front j u).length = 3+u.length := by
  simp [front];omega

theorem cursor (V : Image) (k j : ℕ) (u : List ℤ) :
    V.fill k (pair j u) (k+1) = j :=
  Image.inside (i:=1) (xs:=pair j u) rfl _ _

theorem old (V : Image) (k j : ℕ) {u : List ℤ} {z : ℤ} (h : u[i]? = some z) :
    V.fill k (pair j u) (k+3+i) = z := by
  change V.fill k ([1,(j:ℤ),(u.length:ℤ)] ++ (u++u)) (k+3+i) = _
  rw [Image.append, Image.append]
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  change ((V.fill _ _).fill (k+3) u).fill (k+3+u.length) u (k+3+i) = _
  rw [Image.outside _ _ _ (by omega)]
  exact Image.inside h _ _

theorem replaceLeft (V : Image) (k : ℕ) (u v t : List ℤ) (h : u.length = v.length) :
    (V.fill k (u++t)).fill k v = V.fill k (v++t) := by
  rw [Image.append,Image.append,h]
  funext i
  by_cases hi : i < k+v.length
  · rw [Image.outside _ (k+v.length) t (Or.inl hi)]
    by_cases h0 : i < k
    · rw [Image.outside _ _ _ (Or.inl h0),Image.outside _ _ _ (Or.inl hi),
        Image.outside _ _ _ (Or.inl h0),Image.outside _ _ _ (Or.inl h0)]
    · obtain ⟨j,rfl⟩ : ∃ j, i = k+j := ⟨i-k,by omega⟩
      have hj : j < v.length := by omega
      rw [Image.inside (List.getElem?_eq_getElem hj),Image.inside (List.getElem?_eq_getElem hj)]
  · rw [Image.outside _ _ _ (Or.inr (le_of_not_gt hi))]
    by_cases hu : i < k+v.length+t.length
    · obtain ⟨j,rfl⟩ : ∃ j, i = k+v.length+j := ⟨i-(k+v.length),by omega⟩
      have hj : j < t.length := by omega
      rw [Image.inside (List.getElem?_eq_getElem hj),Image.inside (List.getElem?_eq_getElem hj)]
    · rw [Image.outside _ _ _ (by omega),Image.outside _ _ _ (by omega),
        Image.outside _ _ _ (by omega),Image.outside _ _ _ (by omega)]

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
