import FastLedgerTabulate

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
open Line.ZTransform
namespace Strand
open Spectrum
variable {S : α → Spec}

structure Block where
  cfg : Spec
  rows : ℕ
  cell : Fin rows → Fin cfg.length → VecZ

namespace Block

def line (b : Block) (r : Fin b.rows) := makeLine b.cfg (b.cell r)
def buffers (b : Block) := Array.ofFn b.line
def dummy : LineData := ⟨⟨1,0,0⟩,fun _ ↦ 0⟩
def storage := (tables.pair (tape.array dummy)).via (fun b : Block ↦ (b.cfg,b.buffers))
def width (s : Spec) (r : ℕ) := (18*s.L+11)+(r+r*(18*s.L+17)+1)+1
def charge (s : Spec) (r P : ℕ) :=
  107*s.length*P + ((cost s+(cost s+cost s+1)+1+3)*r+1)+1

theorem measure : Measured storage :=
  Measured.via (Measured.pair (Measured.array tapeMeasure dummy) tables) _

theorem length (b : Block) : (storage.pack b).length = width b.cfg b.rows := by
  have hs : UniformWidth tape b.buffers (18*b.cfg.L+17) :=
    UniformWidth.ofFn (f:=b.line) (fun i ↦ tapeWords _)
  change (World.join (tables.pack b.cfg) (tape.arrayWords b.buffers)).length = _
  rw [World.join,List.length_cons,List.length_append,tableSize,hs.length,buffers,Array.size_ofFn]
  rfl

theorem room {s : Spec} {r : ℕ} (h : 0 < s.length) (hr : 0 < r) :
    width s r ≤ 175*(r*s.length) := by
  have ht : s.L ≤ 4*s.length := (Blue.lengthBound h).2
  have hl := Nat.mul_le_mul_left r ht
  have hu := Nat.le_mul_of_pos_left s.length hr
  have hv := Nat.le_mul_of_pos_right r h
  unfold width
  nlinarith only [ht,hl,hu,hv,h]

theorem time {s : Spec} {r P : ℕ} (h : 1 < s.length) (hr : 0 < r) :
    charge s r P ≤ 107*s.length*P + 211*(r*s.length)*axisLoad s.length := by
  have ht : s.L ≤ 4*s.length := (Blue.lengthBound (by omega : 0 < s.length)).2
  have hu : s.m+1 ≤ axisLoad s.length := by
    rw [axisLoad,ite_eq_right (by omega)]
    exact Nat.succ_le_succ (Blue.levelBound _)
  have he := Nat.mul_le_mul ht hu
  have hl : 1 ≤ s.length*axisLoad s.length :=
    Nat.mul_pos (by omega) (by omega)
  have hg := Nat.mul_le_mul_left r he
  have hp := Nat.mul_le_mul_left r hl
  unfold charge cost
  nlinarith only [hg,hp,hr]

end Block
end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
