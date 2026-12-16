import FastBrushNumbers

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
namespace Brush
open Ledger Ledger.Strand Safe
open Poles Finset Spread Spread.TwoPass
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Feed
open Chunk
variable {I B : α → ℕ} {ord : Bool}

def clamped (N i : ℕ) := rank N i % (degree N i).totient
def key (N i : ℕ) := Columns.unitAt (degree N i) (clamped N i)
def input (N : ℕ) (ord : Bool) (i : ℕ) :=
  if live N i then Exact.row N ord ⟨degree N i,key N i⟩ else 0
def packet (N : ℕ) (ord : Bool) (i : ℕ) : Packet :=
  ⟨↑(MainFFT.len N * val (key N i)),degree N i,input N ord i⟩

theorem positive (N i : ℕ) (ord : Bool) : 0 < (packet N ord i).d :=
  Int.natCast_pos.mpr (Nat.succ_pos _)

theorem agree (N : ℕ) (ord : Bool) (i r j : ℕ) :
    TwoPass.termAt (MainFFT.len N) (bitsIn N) (wideWidth N) (packet N ord i)
      (Chunk.shift N r) j = Chunk.addend N ord i r j := by
  by_cases hv : live N i
  · rw [Chunk.addend,ite_eq_left hv,Chunk.piece,packet,input,ite_eq_left hv,key,clamped,
      Nat.mod_eq_of_lt hv,Transfer.packet,Chunk.source,MainFFT.sizeEq]
  · rw [Chunk.addend,ite_eq_right hv,TwoPass.termAt,packet,input,ite_eq_right hv]
    split
    · simp [times]
    · rfl

variable (h : Cook.Inputs W) (data : Ledger.Supplied W) (hi : Num W.env I)
include h data hi

theorem units : Num W.env (fun x ↦ (degree (W.N x) (I x)).totient) := by
  have hp (x : α) : 0 < degree (W.N x) (I x) := Nat.succ_pos _
  have hl (x : α) := Nat.lt_succ_of_lt (mem_Ico.mp
    (Chunk.valid (N:=W.N x) (by have := h.large x;omega) (I x))).2
  exact (data.indices.units (Numbers.modulus h hi) hl hp).eq (fun x ↦ Machine.Mixed.sizeEq (hp x) _)

theorem enabled : Terms.Flag W (fun x ↦ live (W.N x) (I x)) :=
  Terms.Flag.lt (Numbers.index h hi) (units h data hi)

theorem unit : Num W.env (fun x ↦ val (key (W.N x) (I x))) := by
  have hp (x : α) : 0 < degree (W.N x) (I x) := Nat.succ_pos _
  have hl (x : α) := Nat.lt_succ_of_lt (mem_Ico.mp
    (Chunk.valid (N:=W.N x) (by have := h.large x;omega) (I x))).2
  have hr := (Numbers.index h hi).mod (units h data hi)
  have ht (x : α) : clamped (W.N x) (I x) < (Machine.Mixed.radix (hp x)).shape.size := by
    rw [Machine.Mixed.sizeEq (hp x)]
    exact Nat.mod_lt _ (Nat.totient_pos.mpr (hp x))
  exact (data.indices.toUnit (Numbers.modulus h hi) hl hp hr ht).1.eq
    (fun x ↦ by rw [key,Columns.unitAt,dite_eq_left (hp x),clamped])

theorem read (ord : Bool) : V W.env (fun x ↦ input (W.N x) ord (I x)) := by
  have he := data.read (Numbers.modulus h hi) (fun x ↦
    Chunk.valid (by have := h.large x;omega) _) (fun x ↦ key (W.N x) (I x)) (unit h data hi)
  have hv : V W.env (fun x ↦ Exact.row (W.N x) ord ⟨degree (W.N x) (I x),key (W.N x) (I x)⟩) := by
    cases ord
    · exact he.1
    · exact he.2
  exact V.select (enabled h data hi).val hv (V.const 0)

end Feed
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
