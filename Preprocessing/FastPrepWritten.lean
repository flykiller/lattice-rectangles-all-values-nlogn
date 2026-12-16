import FastPrepSampleError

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
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {d : Codec γ} {y : α → γ}

def endAt (n : α → ℕ) (xs : α → List ℤ) := fun x ↦ n x+(xs x).length

def written (X : Frame α) (n : α → ℕ) (xs : α → List ℤ) :=
  (X.after n xs).before (endAt n xs)

theorem Located.writtenSpan (h : X.Located n (fun x ↦ (xs x).length))
    (hw : ∃ D, ∀ x, 2^32 ≤ X.N x → ∀ z ∈ xs x, Width.Small (D*precision (X.N x)) z) :
    (X.written n xs).Span n xs := by
  refine ⟨(X.writtenBefore n xs).number h.start,hw,?_⟩
  intro x m w M hx i z he
  obtain ⟨hs,rfl,hl,_,ht⟩ := hx
  have hh := h.low x ⟨hs.large,hs.room⟩
  have hi := (List.getElem?_eq_some_iff.mp he).choose
  have hu : n x+i < endAt n xs x := Nat.add_lt_add_left hi _
  refine ⟨hu.trans_le hl,?_⟩
  rw [ht _ (hh.trans (Nat.le_add_right _ _)) hu]
  exact congrArg (fun z : ℤ ↦ (z:Word w)) (Image.inside he _ _)

theorem Located.writtenView {f' : ℕ → γ}
    (h : X.Located n (fun x ↦ (d.pack (f' (X.N x))).length)) (hb : BSize.Family d f') :
    d.view (X.written n (fun x ↦ d.pack (f' (X.N x)))) (fun x ↦ f' (X.N x)) := by
  obtain ⟨D,t⟩ := hb.uniform
  exact d.load (h.writtenSpan ⟨D,fun x hx ↦ (t _ hx).width⟩)

def Supplies (X : Frame α) (n : α → ℕ) (d : Codec γ) (y : α → γ) (t : α → ℕ) :=
  X.Saves n (fun x ↦ d.pack (y x)) t ∧ d.view (X.written n (fun x ↦ d.pack (y x))) y

theorem Values.supply {f' : ℕ → γ}
    (h : Values (X.before n) (fun x ↦ d.pack (f' (X.N x))))
    (loc : X.Located n (fun x ↦ (d.pack (f' (X.N x))).length))
    (hb : BSize.Family d f') :
    X.Supplies n d (fun x ↦ f' (X.N x)) (fun x ↦ precision (X.N x)) :=
  ⟨h.save loc,loc.writtenView hb⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
