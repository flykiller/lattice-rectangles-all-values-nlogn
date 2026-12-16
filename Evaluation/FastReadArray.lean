import FastReadFields

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

namespace Codec
open Calc
variable {γ : Type} {d : Codec γ} {v : α → Array γ}

/-- Header first, then one relative pointer per element, then the
    concatenated contents. The same layout works for ragged arrays. -/
def offset (d : Codec γ) (v : Array γ) (i : ℕ) :=
  ((v.toList.take i).flatMap d.pack).length

def offsets (d : Codec γ) (v : Array γ) :=
  (List.range v.size).map (fun i ↦ (d.offset v i:ℤ))

def contents (d : Codec γ) (v : Array γ) := v.toList.flatMap d.pack

def arrayWords (d : Codec γ) (v : Array γ) :=
  (v.size:ℤ) :: (d.offsets v ++ d.contents v)

theorem offsetsLength (d : Codec γ) (u : Array γ) : (d.offsets u).length = u.size := by
  simp [offsets]

theorem arrayLength (d : Codec γ) (u : Array γ) :
    (d.arrayWords u).length = u.size + (d.contents u).length + 1 := by
  rw [arrayWords,List.length_cons,List.length_append,offsetsLength]

theorem offsetsGet (d : Codec γ) (u : Array γ) (hi : i < u.size) :
    (d.offsets u)[i]? = some (d.offset u i:ℤ) := by
  have hp : i < (List.range u.size).length := by simpa only [List.length_range]
  rw [offsets,List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem_range]
  rfl

theorem contentsGet (d : Codec γ) (u : Array γ) (hi : i < u.size) {z : ℤ}
    (he : (d.pack u[i])[j]? = some z) : (d.contents u)[d.offset u i + j]? = some z := by
  have ht : i < u.toList.length := by simpa only [Array.length_toList]
  have hl : j < (d.pack u[i]).length := (List.getElem?_eq_some_iff.mp he).choose
  have h : d.contents u = (u.toList.take i).flatMap d.pack ++
      (d.pack u[i] ++ (u.toList.drop (i+1)).flatMap d.pack) := by
    conv => lhs; unfold contents; rw [← List.take_append_drop i u.toList]
    rw [List.drop_eq_getElem_cons ht,List.flatMap_append,List.flatMap_cons,Array.getElem_toList]
  rw [h,offset,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left hl,he]

theorem arraySize (h : W.Span n (fun x ↦ d.arrayWords (v x))) :
    Num W.env (fun x ↦ (v x).size) := h.head

theorem arrayGet (h : W.Span n (fun x ↦ d.arrayWords (v x))) (hp : Num W.env p)
    (hi : ∀ x, p x < (v x).size) :
    d.view W (fun x ↦ (v x)[p x]'(hi x)) := by
  have ht := arraySize h
  have hl : Num W.env (fun x ↦ (d.offsets (v x)).length) :=
    ht.eq (fun x ↦ (offsetsLength ..).symm)
  unfold arrayWords at h
  have hh : Num W.env (fun x ↦ d.offset (v x) (p x)) :=
    h.tail.fst.read hp (fun x ↦ d.offsetsGet (v x) (hi x))
  apply d.load
  exact (h.tail.snd hl).slice hh (fun x _ _ hj ↦ d.contentsGet _ (hi x) hj)

end Codec
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
