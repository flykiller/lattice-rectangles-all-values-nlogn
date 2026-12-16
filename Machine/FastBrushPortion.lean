import FastBrushWeight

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
namespace Portion
open Chunk
variable {b : ℕ} {ord : Bool} {I B J : α → ℕ}

def start (N b i : ℕ) := b*Chunk.length N+i
def blocks (N b : ℕ) :=
  Array.ofFn fun i : Fin (Chunk.length N) ↦ Feed.pair N (start N b i.val)
def table := Feed.code.array (#[],#[])
def time (N : ℕ) := (Feed.time N+3)*Chunk.length N+1

theorem measure : Measured table := Measured.array Feed.measure _

theorem words (N b : ℕ) : (table.pack (blocks N b)).length =
    4*entries N+4*Chunk.length N+1 := by
  change (Feed.code.arrayWords (Array.ofFn fun i : Fin (Chunk.length N) ↦
    Feed.pair N (start N b i.val))).length = _
  rw [tabLength Feed.code _ (fun _ ↦ 4*Chunk.nodeCount N+3) (fun _ ↦ Feed.words ..),
    sum_const,card_range,smul_eq_mul,entries]
  ring

theorem space (hn : 2 ≤ N) (b : ℕ) : (table.pack (blocks N b)).length ≤ 345*N := by
  rw [words]
  have := entriesBound hn
  have := Chunk.small hn
  omega

theorem cost (hn : 2 ≤ N) : time N ≤ 853*N := by
  have he : time N = 10*entries N + 6*Chunk.length N + 1 := by
    unfold time Feed.time entries
    ring
  rw [he]
  have := entriesBound hn
  have := Chunk.small hn
  omega

theorem beginAt (h : Cook.Inputs W) (hb : Num W.env B) (hi : Num W.env I) :
    Num W.env (fun x ↦ start (W.N x) (B x) (I x)) :=
  (hb.mul (Numbers.batchSize h)).add hi

theorem issue (h : Cook.Inputs W) (data : Ledger.Supplied W) (hb : Num W.env B) :
    Issued W (fun x ↦ table.pack (blocks (W.N x) (B x))) (fun x ↦ time (W.N x)) := by
  refine Issued.tabulate (E:=Feed.code)
    (f:=fun x (i : Fin (Chunk.length (W.N x))) ↦ Feed.pair (W.N x) (start (W.N x) (B x) i.val))
    (t:=fun x ↦ Feed.time (W.N x)) Feed.measure (Numbers.batchSize h) ?_
  intro β U q i v hi _
  have g := Feed.run (h.extend v) (data.extend v) (beginAt (h.extend v) (v.number hb) hi)
  rw [show U.N = (fun y ↦ W.N (q y)) from funext v.size] at g
  exact g

theorem fetch (u : Packed W table (fun x ↦ blocks (W.N x) (B x)))
    (hi : Num W.env I) (hl : ∀ x, I x < Chunk.length (W.N x)) :
    Packed W Feed.code (fun x ↦ Feed.pair (W.N x) (start (W.N x) (B x) (I x))) :=
  tabGet (E:=Feed.code) (deflt:=(#[],#[]))
    (f:=fun x (i : Fin (Chunk.length (W.N x))) ↦ Feed.pair (W.N x) (start (W.N x) (B x) i.val))
    u (fun x ↦ ⟨I x,hl x⟩) hi

end Portion
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
