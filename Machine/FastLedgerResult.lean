import FastLedgerLoop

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
variable {F : Codec γ} {A : α → ℕ → γ} {D : α → ℕ → ℕ}

def bundle (F : Codec γ) := Codec.unsigned.pair (F.pair F)

def result (size : α → ℕ) (A : α → ℕ → γ) (x : α) : ℕ × γ × γ :=
  (size x,A x (size x),A x (size x))

theorem bundleWidth (F : Codec γ) (i : ℕ) (v : γ) :
    ((bundle F).pack (i,v,v)).length = 3+(F.pack v).length+(F.pack v).length :=
  sizeEq _ _

theorem measure (m : Measured F) : Measured (bundle F) := by
  have p : Measured (F.pair F) := Measured.pair m F
  intro α W n v h
  exact Measured.pair p Codec.unsigned (a':=v) h

theorem read (h : Packed W (bundle F) (result size A)) :
    Packed W F (fun x ↦ A x (size x)) :=
  (Packed.split (Packed.split h).2).2

theorem Plan.output (h : Plan W F size A D)
    (s : Emits W (fun x ↦ F.pack (A x 0)) t) :
    Writer W (fun x ↦ (bundle F).pack (result size A x))
      (fun x ↦ 2*t x+4+(∑ i ∈ range (size x), D x i)+
        size x*(2*(F.pack (A x 0)).length+4)) := by
  have hw := h.writer s
  rw [funext (h.timeEq t)] at hw
  exact hw

theorem Plan.uniform {r : α → ℕ} (h : Plan W F size A (fun x _ => r x))
    (s : Emits W (fun x ↦ F.pack (A x 0)) t) :
    Writer W (fun x ↦ (bundle F).pack (result size A x))
      (fun x ↦ 2*t x+4+size x*(r x+2*(F.pack (A x 0)).length+4)) := by
  apply (h.output s).bound
  intro x _
  rw [sum_const,card_range,smul_eq_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
  omega

end Layers
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
