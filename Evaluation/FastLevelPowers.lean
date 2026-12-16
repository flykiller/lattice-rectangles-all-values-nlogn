import FastRegQuery
import FastLevelInterval
namespace Rectangles.Analysis.Digits.Fast.Level
open Line Line.Fixed Safe Far Transfer
open Series (Counted)
set_option maxHeartbeats 650000
set_option maxRecDepth 8192
variable {N s b k d j : ℕ} {w p : Bool}

open Finset



theorem powerSize (N d : ℕ) :
    (makePowers N d).size = d+1 ∧
    ∀ j < d+1, ((makePowers N d).getD j #[]).size = N.sqrt+2 := by
  constructor
  · simp [makePowers]
  · intro i hi
    rw [makePowers,tabGet _ _ hi,powerRow,scanSize]

theorem powerCast (t : Array ℕ) (i : ℕ) :
    (t.map fun v : ℕ => (v:ℂ)).getD i 0 = (t.getD i 0:ℂ) := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases t[i]? <;> simp

theorem powerRowEq (j n : ℕ) :
    (powerRow j n).map (fun v : ℕ => (v:ℂ)) =
      Line.scan (0:ℂ) (fun i a => a+(i:ℂ)^j) n := by
  unfold powerRow
  induction n with
  | zero => simp [Line.scan]
  | succ n ih =>
    rw [Line.scan,Line.scan,Array.map_push,← ih,powerCast]
    simp



theorem powersCost (P : Powers) (n d : ℕ) :
    (takePowers P n d).reads ≤ (d+1)*2 :=
  tabulateBound (powerAt P n) (d+1) 2 (fun _ _ => Nat.le_refl 2)

theorem powerTableEntry (N n d : ℕ) (hj : j < d+1) :
    ((takePowers (makePowers N d) n d).data.getD j 0:ℂ) =
    ((Array.ofFn fun i : Fin (d+1) =>
      Line.scan (0:ℂ) (fun k a => a+(k:ℂ)^i.val) (N.sqrt+1)).getD j #[]).getD (n+1) 0 := by
  rw [takePowers,tabulateEq _ _ hj]
  change (((makePowers N d).getD j #[]).getD (n+1) 0:ℂ) = _
  rw [makePowers,tabGet _ _ hj,tabGet _ _ hj,← powerRowEq,powerCast]

theorem powersEq (N n : ℕ) (hj : j < Nodal.orders+1) :
    ((takePowers (makePowers N Nodal.orders) n Nodal.orders).data.getD j 0:ℂ) =
      ((Nodal.powersTable N).getD j #[]).getD (n+1) 0 :=
  powerTableEntry N n Nodal.orders hj

noncomputable def polyResult (N : ℕ) (w : Bool) (a β c e : ℂ) (v : Array ℕ) :=
  ∑ j ∈ range (Nodal.orders+1), (Nodal.rowPoly w (growthR N) a β c e).coeff j * (v.getD j 0:ℂ)

theorem polyResultEq (N n : ℕ) (w : Bool) (a β c e : ℂ) :
    polyResult N w a β c e (takePowers (makePowers N Nodal.orders) n Nodal.orders).data =
      Nodal.arrayReg N w a β c e n := by
  unfold polyResult Nodal.arrayReg
  refine sum_congr rfl fun j hj => ?_
  exact congrArg (_ * ·) (powersEq N n (mem_range.mp hj))

end Rectangles.Analysis.Digits.Fast.Level
