import FastPrepLiftEntry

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

variable {ι : Type} {E : α → ι → ℤ}
variable {v' z' : α → VecZ} {A : α → NodesZ} {b' : α → ℕ}

variable {w' p' : Bool} {C' : α → ChildZ} {T' : α → Level.BankZ}

variable {P' Q' : α → Transfer.Pile} {x' y' : α → ℕ × Transfer.Coeffs}

variable {P₀ Q₀ : Transfer.Pile}

theorem nilAt (i : ℕ) : atPile [] i = (0,#[]) := by
  simp [atPile,Array.getD_eq_getD_getElem?]

theorem headAt (x : ℕ × Transfer.Coeffs) (p : Transfer.Pile) : atPile (x::p) 0 = x := by
  simp [atPile,Array.getD_eq_getD_getElem?]

theorem tailAt (x : ℕ × Transfer.Coeffs) (p : Transfer.Pile) (i : ℕ) :
    atPile (x::p) (i+1) = atPile p i := by
  simp [atPile,Array.getD_eq_getD_getElem?]

theorem appendAt (p : Transfer.Pile) (a : ℕ × Transfer.Coeffs) (i : ℕ) :
    atPile (p ++ [a]) i = if i = p.length then a else atPile p i := by
  induction p generalizing i with
  | nil =>
    cases i
    · simp [headAt]
    · simp [tailAt,nilAt]
  | cons x p ih =>
    cases i
    · simp [headAt]
    · simp [tailAt,ih]

theorem mergeLength (p q : Transfer.Pile) :
    (Transfer.merge p q).length = min p.length q.length := by
  induction p generalizing q with
  | nil => simp [Transfer.merge]
  | cons x p ih =>
    cases q
    · simp [Transfer.merge]
    · simp only [Transfer.merge,List.length_cons,ih]
      omega

theorem mergeAt (p q : Transfer.Pile) (i : ℕ) :
    atPile (Transfer.merge p q) i = if i < min p.length q.length then
      ((atPile p i).1,Transfer.plus (atPile p i).2 (atPile q i).2) else (0,#[]) := by
  induction p generalizing q i with
  | nil => simp [Transfer.merge,nilAt]
  | cons x p ih =>
    cases q
    · simp [Transfer.merge,nilAt]
    · cases i
      · simp [Transfer.merge,headAt]
      · simp [Transfer.merge,tailAt,ih]

end Lift
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
