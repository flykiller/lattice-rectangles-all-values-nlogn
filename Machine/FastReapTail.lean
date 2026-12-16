import FastReapFill
import FastArenaProgram

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 136000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Exit
variable {r t : Bank w} {D b d j' : ℕ}

noncomputable def pos (N : ℕ) := Arena.endAt Answers.solved N-N
def out (N : ℕ) := List.ofFn (fun j : Fin N ↦ Answers.atIndex N j.val)
def output (N : ℕ) (T : Mem w) :=
  ∀ i < N, T (pos N+i) = (Answers.atIndex N i : Word w)

theorem tail (N : ℕ) : ∃ l : List ℤ, Answers.solved.pack N = l ++ out N := by
  let u := Prefix.solved.pack N
  let v := (List.range N).map (fun i : ℕ ↦ (i:ℤ))
  refine ⟨(u.length : ℤ)::(u ++ ((N:ℤ)::v)),?_⟩
  change World.join u (Bins.code.pack (Bins.row N (Answers.atIndex N))) = _
  simp only [World.join,Ledger.Bins.cells,List.cons_append,List.append_assoc,out,v]

theorem low (N : ℕ) : divisionSpace N ≤ pos N := by
  obtain ⟨l,hl⟩ := tail N
  rw [pos,Arena.endAt,Arena.start,hl,List.length_append,out,List.length_ofFn]
  omega

theorem endEq (N : ℕ) : pos N+N = Arena.endAt Answers.solved N := by
  rw [pos,Nat.sub_add_cancel]
  have := Arena.floor Answers.solved N
  unfold divisionSpace at this
  omega

theorem present (h : Arena.InMemory Answers.solved N T) : output N T := by
  intro i hi
  obtain ⟨l,hl⟩ := tail N
  have he : pos N+i = Arena.start N+(l.length+i) := by
    rw [pos,Arena.endAt,hl,List.length_append,out,List.length_ofFn]
    omega
  rw [he]
  apply h.2
  rw [hl,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,out,
    List.getElem?_ofFn,dite_eq_left hi]

theorem pointer :
    Num (Arena.readyFrame Answers.solved).world.env
      (fun x ↦ pos x.N) := by
  have hb := Answers.assembled.bound
  have hu := Packed.measure (Arena.loaded hb) hb.measured
  have hv := (Arena.readyFrame Answers.solved).input
  have hd := Relocate.destination (Arena.readyFrame Answers.solved)
  exact (hd.add hu).sub hv

end Exit
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
