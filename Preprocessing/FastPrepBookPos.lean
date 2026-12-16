import FastPrepPlanProgram

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 195000
attribute [local irreducible] Level.prepare Level.slots Level.width Transfer.localSize Transfer.rep
  Direction.store Direction.table

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Lift
open Cells.Setup.Frame Transfer
variable {d D u₀ b l z : ℕ} {u' d' e' i' j' s' m' l' r' : α → ℕ}

inductive Side where
  | right | left | child

def step (h : Side) (d u : ℕ) := if h matches .child then u else d

def start (h : Side) (d D i : ℕ) :=
  if h matches .child then i*d else i*d/D*D

def stop (h : Side) (d i : ℕ) := if h matches .left then i*d else (i+1)*d

noncomputable def page (h : Side) (N d D u i j : ℕ) :=
  Level.prepare N (Charts.table N) (rep N (localSize N d) j)
    (localSize N (step h d u)) (start h d D i) (stop h d i)

noncomputable def book (h : Side) (N d D u : ℕ) : Level.Index :=
  Array.ofFn fun i : Fin (N.sqrt/d) ↦
    Array.ofFn fun j : Fin (Level.slots N d) ↦ page h N d D u i j

theorem stepNum (h : Side) (hd : Num W.env d') (hu : Num W.env u') :
    Num W.env (fun x ↦ step h (d' x) (u' x)) := by
  cases h
  · exact hd
  · exact hd
  · exact hu

theorem startNum (h : Side) (hd : Num W.env d') (he : Num W.env e') (hi : Num W.env i') :
    Num W.env (fun x ↦ start h (d' x) (e' x) (i' x)) := by
  cases h
  · exact ((hi.mul hd).div he).mul he
  · exact ((hi.mul hd).div he).mul he
  · exact hi.mul hd

theorem stopNum (h : Side) (hd : Num W.env d') (hi : Num W.env i') :
    Num W.env (fun x ↦ stop h (d' x) (i' x)) := by
  cases h
  · exact (hi.add (Num.const 1)).mul hd
  · exact hi.mul hd
  · exact (hi.add (Num.const 1)).mul hd

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
