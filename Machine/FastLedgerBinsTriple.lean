import FastLedgerBinsRun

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

theorem Issued.pair {δ : Type} {F : Codec γ} {G : Codec δ} {a : α → γ} {b : α → δ}
    (m : Measured F) (ha : Issued W (fun x ↦ F.pack (a x)) n)
    (hb : Issued W (fun x ↦ G.pack (b x)) t) :
    Issued W (fun x ↦ (F.pair G).pack (a x,b x)) (fun x ↦ n x+t x+1) :=
  ha.next m (fun v _ ↦ hb.extend v)

namespace Bins
open Strand Ledger.Group
variable {d' e' r l : ℕ} {u v : ℕ → ℤ}
variable {addr : α → ℕ → ℕ} {f : α → ℕ → ℤ}
abbrev Sample := ℕ × VecZ
variable {stream : α → ℕ → Sample}

def accumulate (a : ℕ → ℕ) (g : ℕ → Sample) (n j : ℕ) :=
  ∑ r ∈ range n, if a r = j then g r else 0

def first (g : ℕ → Sample) (i : ℕ) := ((g i).1:ℤ)
def real (g : ℕ → Sample) (i : ℕ) := (g i).2.1
def imag (g : ℕ → Sample) (i : ℕ) := (g i).2.2

theorem elements (a : ℕ → ℕ) (g : ℕ → Sample) (n j : ℕ) :
    value a (first g) n j = ((accumulate a g n j).1:ℤ) ∧
    value a (real g) n j = (accumulate a g n j).2.1 ∧
    value a (imag g) n j = (accumulate a g n j).2.2 := by
  induction n with
  | zero => simp [value,accumulate]
  | succ n ih =>
    simp only [value,accumulate,sum_range_succ] at *
    rcases ih with ⟨hl,hr,hi⟩
    rw [hl,hr,hi]
    by_cases h : a n = j <;> simp [h,first,real,imag]

def triplet := output.pair (output.pair output)
def three (p n : ℕ) (a : ℕ → ℕ) (g : ℕ → Sample) :=
  (result p n a (first g),result p n a (real g),result p n a (imag g))
def fee (p n : ℕ) := cost p n+(cost p n+cost p n+1)+1

theorem measureThree : Measured triplet := Measured.pair (Measured.pair measureOutput _) _

theorem width (p n : ℕ) (a : ℕ → ℕ) (g : ℕ → Sample) :
    (triplet.pack (three p n a g)).length = 6*p+11 := by
  simp only [triplet,three,Codec.pairLength,words]
  omega

theorem fetch (g : Packed W triplet (fun x ↦ three (p x) (n x) (addr x) (stream x)))
    (hi : Num W.env t) (hl : ∀ x, t x < p x) :
    Num W.env (fun x ↦ (accumulate (addr x) (stream x) (n x) (t x)).1) ∧
    V W.env (fun x ↦ (accumulate (addr x) (stream x) (n x) (t x)).2) := by
  obtain ⟨a,b⟩ := Packed.split g
  obtain ⟨c,d⟩ := Packed.split b
  exact ⟨(read (f:=fun x ↦ first (stream x)) a hi hl).eq (fun _ ↦ (elements ..).1),
    (read (f:=fun x ↦ real (stream x)) c hi hl).eq (fun _ ↦ (elements ..).2.1),
    (read (f:=fun x ↦ imag (stream x)) d hi hl).eq (fun _ ↦ (elements ..).2.2)⟩

end Bins
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
