import FastPrepMeasure

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 130000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace Frame
variable {W : World α} {U : World β} {q : β → α} {xs ys : α → List ℤ}


variable {A : α → Array γ} {e : Codec γ}

variable {δ : Type} {d : Codec δ} {a' : α → γ} {b' : α → δ} {deflt : γ}

theorem Measured.array (h : Measured e) (deflt : γ) : Measured (e.array deflt) := by
  intro α W n A g
  have ht := Codec.arraySize (d := e) (v := A) g
  apply World.branchNum (b := fun x ↦ 0 < (A x).size) (Codec.testLt (Num.const 0) ht)
  · exact h.last (A := fun x : {a // 0 < (A a).size} ↦ A x.val) (g.pull Subtype.val) (fun x ↦ x.property)
  · apply (Num.const 1).eq
    intro x
    have hu : (A x.val).size = 0 := Nat.eq_zero_of_not_pos x.property
    rw [Array.size_eq_zero_iff.mp hu]
    rfl

theorem Measured.plane (h : Measured e) (deflt : γ) : Measured (e.plane deflt) :=
  Measured.array (h.array deflt) #[]

theorem Measured.block : Measured Codec.block :=
  Measured.via (Measured.pair (Measured.pair (Measured.plane FixedWidth.vec.measured 0)
    Codec.vecList) (Codec.unsigned.array 0)) (fun v : Box.Block ↦ (v.ranks,v.reserved,v.sums))

theorem Measured.rows : Measured Codec.rows :=
  Measured.plane (Measured.pair Measured.block Codec.block) (Box.empty,Box.empty)

theorem Measured.page : Measured Codec.page :=
  Measured.via (Measured.plane (Measured.plane Measured.rows #[]) #[]) (fun v : Box.PageZ ↦ v.pages)

theorem Measured.boxes : Measured Codec.boxes :=
  Measured.plane Measured.page ⟨#[],#[]⟩

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
