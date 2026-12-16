import FastPrepLeafPair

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


variable {A : α → Array γ} {e : Codec γ}

variable {f' : α → Fin k → γ}

theorem Writer.flat (h : ∀ i, Writer W (fun x ↦ e.pack (f' x i)) t) :
    Writer W (fun x ↦ (List.ofFn (f' x)).flatMap e.pack) (fun x ↦ k*t x+1) := by
  induction k with
  | zero =>
    have hv : Fields W (fun _ ↦ []) := .nil
    refine (hv.writer.eq ?_).bound ?_
    · intro x
      simp only [List.ofFn_zero,List.flatMap_nil]
    · intro x _
      rw [zero_mul,zero_add]
  | succ k ih =>
    have r := ih (f' := fun x j ↦ f' x j.succ) (fun j ↦ h j.succ)
    refine (((h 0).append r).eq ?_).bound ?_
    · intro x
      simp only [List.ofFn_succ,List.flatMap_cons]
    · intro x _
      rw [Nat.succ_mul]
      omega

theorem Writer.position (h : ∀ i, Writer W (fun x ↦ e.pack (f' x i)) t) (hi : i ≤ k) :
    Num W.env (fun x ↦ e.offset (Array.ofFn (f' x)) i) := by
  induction i with
  | zero => exact (Num.const 0).eq (by intro; simp [Codec.offset])
  | succ i ih =>
    have hh := Nat.lt_of_succ_le hi
    apply ((ih hh.le).add (h ⟨i,hh⟩).length).eq
    intro x
    rw [Image.offsetNext e (by rw [Array.size_ofFn]; exact hh),Array.getElem_ofFn]

theorem Writer.offsets (h : ∀ i, Writer W (fun x ↦ e.pack (f' x i)) t) (hi : i ≤ k) :
    Fields W (fun x ↦ Image.links e (Array.ofFn (f' x)) i) := by
  induction i with
  | zero => exact .nil
  | succ i ih =>
    have hh := Nat.le_of_succ_le hi
    apply ((ih hh).append (Fields.single (Writer.position h hh).val)).via
    intro x
    rw [Image.linksNext]

theorem Writer.finite (h : ∀ i, Writer W (fun x ↦ e.pack (f' x i)) t) :
    Writer W (fun x ↦ e.arrayWords (Array.ofFn (f' x))) (fun x ↦ k*t x+2) := by
  have a := (Fields.cons (Z.nat k) (Writer.offsets h le_rfl)).writer
  refine ((a.append (Writer.flat h)).eq ?_).bound ?_
  · intro x
    simp only [Codec.arrayWords,Codec.offsets,Codec.contents,Array.size_ofFn,Array.toList_ofFn,
      Image.links,List.cons_append]
  · intro x _
    omega
end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
