import FastLedgerVisits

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
variable {r l e' d' : ℕ} {u : Shape}

/-- Outputs and loads of a line FFT plus its pointwise products.
    Shared constants are charged separately once per axis. -/
def axisCost (n : ℕ) :=
  if n ≤ 1 then 0 else if n = 2 then 2 else 12*n + 12*n*(Nat.clog 2 n+1)+4*n

def passCost : Shape → ℕ
  | .one => 0
  | .axis n => axisCost n
  | .both a b => a.size * passCost b + b.size * passCost a

theorem measured (n A H : ℕ) (f : ℕ → Digits.Code) (hn : 2 < n) :
    let v := Blue.execute n A H f
    v.loads + v.outputs + 4*n ≤ axisCost n ∧ v.peak ≤ 16*n := by
  obtain ⟨hl,hu,hp⟩ := Blue.executeBound n A H f (by omega)
  rw [axisCost,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨Nat.add_le_add_right (Nat.add_le_add hl hu) _,hp⟩

theorem oneAxis (n : ℕ) : axisCost n ≤ 16*n*axisLoad n := by
  unfold axisCost axisLoad
  split
  · omega
  · split
    · next h => subst n;decide
    · rw [Nat.mul_add,Nat.mul_add (16*n)]
      nlinarith only [Nat.zero_le n,Nat.zero_le (n*Nat.clog 2 n)]

theorem fullPass (u : Shape) : passCost u ≤ 16*u.size*height u := by
  induction u with
  | one => exact Nat.zero_le _
  | axis n => exact oneAxis _
  | both a b ia ib =>
    rw [passCost,height,Shape.size]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ ib) (Nat.mul_le_mul_left _ ia)).trans_eq (by ring)

def blockCost (P : ℕ) (u : Shape) := 3*passCost u+8*u.size+3*setup u*P

theorem perBlock (hd : d' ∈ Ico 1 (4*N.sqrt)) (he : e' ∈ divisors d') :
    blockCost (precision N) (layout e') ≤ 587*precision N*(layout e').size := by
  have hh := Nat.mul_le_mul_left (16*(layout e').size) (depthBound hd he)
  have hc := (fullPass _).trans hh
  have hs := Nat.mul_le_mul_right (precision N) (shared (positive (block he).1)).1
  have hr := Nat.le_mul_of_pos_right (layout e').size (precisionPos N)
  unfold blockCost
  nlinarith only [hc,hs,hr]

theorem total (N : ℕ) :
    (∑ d ∈ Ico 1 (4*N.sqrt), ∑ e ∈ divisors d,
      blockCost (precision N) (layout e)) ≤ 9392*N*precision N := by
  exact (sumBudget (587*precision N) (fun _ hd _ he ↦ perBlock hd he)).trans_eq (by ring)

theorem cells (N : ℕ) :
    (∑ d ∈ Ico 1 (4*N.sqrt), ∑ e ∈ divisors d, (layout e).size) ≤ 16*N := by
  simpa only [one_mul] using sumBudget (N:=N) (f:=fun _ e => (layout e).size) 1
    (fun _ _ _ _ => by rw [one_mul])
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
