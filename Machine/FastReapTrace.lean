import FastReapMark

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
namespace Reap
open Ledger Ledger.Strand Safe
open Finset Rectangles.Sieve Rectangles.FastSieve Brush
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Pass
variable {ord : Bool} {r : ℕ} {u : ℕ × ℕ} {f : Rectangles.Sieve.Table}

def change (ord : Bool) (u : ℕ × ℕ) (f : Rectangles.Sieve.Table) : Rectangles.Sieve.Table :=
  fun i ↦ if i = u.1*u.2 then f i - Rectangles.Sieve.factor ord u.1*f u.2 else f i

def applyList (ord : Bool) (l : List (ℕ × ℕ)) (f : Rectangles.Sieve.Table) :=
  l.foldr (change ord) f

def path (N i : ℕ) :=
  (((List.range (Harmonic.budget N)).drop (Harmonic.budget N-i)).filter
    (Order.enabled N)).map (Order.pair N)

def state (N : ℕ) (ord : Bool) (i : ℕ) := applyList ord (path N i) (Brush.estimates N ord)

def cursor (N i : ℕ) := Harmonic.budget N - (i+1)

theorem oneRow (ord : Bool) (k l : ℕ) (f : Rectangles.Sieve.Table) :
    applyList ord (Order.row k l) f = down k (Rectangles.Sieve.factor ord k) l f := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    rw [down,← ih,applyList,applyList,Order.row,List.range_succ,List.map_append,List.foldr_append]
    rfl

theorem many (N : ℕ) (ord : Bool) (ps : List ℕ) (f : Rectangles.Sieve.Table) :
    applyList ord (ps.flatMap (fun p ↦ Order.row p (N/p))) f =
      Rectangles.Sieve.run N ord f ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons,Rectangles.Sieve.run,← ih,← oneRow]
    exact List.foldr_append

theorem beginAt (N : ℕ) (ord : Bool) : state N ord 0 = Brush.estimates N ord := by
  rw [state,path,Nat.sub_zero,List.drop_eq_nil_of_le (by rw [List.length_range])]
  rfl

theorem finish (N : ℕ) (ord : Bool) : state N ord (Harmonic.budget N) =
    Rectangles.Sieve.run N ord (Brush.estimates N ord) (primes N) := by
  rw [state,path,Nat.sub_self,List.drop_zero]
  change applyList ord (Order.visits N) _ = _
  rw [Order.coincide,Order.rows,many]

theorem inside (hi : i < Harmonic.budget N) : cursor N i < Harmonic.budget N := by
  unfold cursor
  omega

theorem advance (hi : i < Harmonic.budget N) :
    path N (i+1) = if Order.enabled N (cursor N i) then
      Order.pair N (cursor N i) :: path N i else path N i := by
  have he : cursor N i+1 = Harmonic.budget N-i := by unfold cursor;omega
  have hl : cursor N i < (List.range (Harmonic.budget N)).length := by
    rw [List.length_range]
    exact inside hi
  change (((List.range _).drop (cursor N i)).filter (Order.enabled N)).map (Order.pair N) = _
  rw [List.drop_eq_getElem_cons hl,List.getElem_range,he,List.filter_cons]
  split <;> rfl

theorem next (ord : Bool) (hi : i < Harmonic.budget N) :
    state N ord (i+1) =
      if Order.enabled N (cursor N i) then
        change ord (Order.pair N (cursor N i)) (state N ord i) else state N ord i := by
  rw [state,advance hi]
  split <;> rfl

end Pass
end Reap
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
