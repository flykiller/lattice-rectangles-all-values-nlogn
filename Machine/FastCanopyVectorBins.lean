import FastCanopyActive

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
namespace Canopy
open Ledger Ledger.Strand Safe
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace VectorBins
variable {A : α → ℕ → ℕ} {f : α → ℕ → VecZ}

def code := Bins.output.pair Bins.output
def output (m n : ℕ) (a : ℕ → ℕ) (f : ℕ → VecZ) :=
  (Bins.result m n a (fun i ↦ (f i).1),Bins.result m n a (fun i ↦ (f i).2))
def time (m n : ℕ) := Bins.cost m n + Bins.cost m n + 1
def value (n : ℕ) (a : ℕ → ℕ) (f : ℕ → VecZ) (j : ℕ) :=
  ∑ i ∈ range n, if a i = j then f i else 0

theorem measure : Measured code := Measured.pair Bins.measureOutput _

theorem words (m n : ℕ) (a : ℕ → ℕ) (f : ℕ → VecZ) :
    (code.pack (output m n a f)).length = 4*m+7 := by
  rw [code,output,Codec.pairLength,Bins.words,Bins.words]
  omega

theorem cost (m n : ℕ) : time m n = 8*m+6*n+9 := by
  unfold time Bins.cost Ledger.Group.Patch.fee
  omega

theorem cells (n : ℕ) (a : ℕ → ℕ) (f : ℕ → VecZ) (j : ℕ) :
    (Bins.value a (fun i ↦ (f i).1) n j,Bins.value a (fun i ↦ (f i).2) n j) =
      value n a f j := by
  induction n with
  | zero => simp [Bins.value,value]
  | succ n ih =>
    simp only [Bins.value,value,sum_range_succ] at *
    rw [← ih]
    split <;> rfl

theorem read (h : Packed W code (fun x ↦ output (p x) (n x) (A x) (f x)))
    (hi : Num W.env t) (hl : ∀ x, t x < p x) :
    V W.env (fun x ↦ value (n x) (A x) (f x) (t x)) := by
  have ha := Bins.read (p:=p) (n:=n) (addr:=A) (f:=fun x i ↦ (f x i).1) h.split.1 hi hl
  have hb := Bins.read (p:=p) (n:=n) (addr:=A) (f:=fun x i ↦ (f x i).2) h.split.2 hi hl
  exact V.eq (u:=fun x ↦ (Bins.value (A x) (fun i ↦ (f x i).1) (n x) (t x),
    Bins.value (A x) (fun i ↦ (f x i).2) (n x) (t x))) ⟨ha,hb⟩ (fun x ↦ cells ..)

theorem run (ha : Bins.Inputs W p n A (fun x i ↦ (f x i).1))
    (hb : Bins.Inputs W p n A (fun x i ↦ (f x i).2)) :
    Issued W (fun x ↦ code.pack (output (p x) (n x) (A x) (f x)))
      (fun x ↦ time (p x) (n x)) :=
  Issued.pair Bins.measureOutput ha.run hb.run

end VectorBins
end Canopy
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
