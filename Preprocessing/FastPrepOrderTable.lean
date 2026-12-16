import FastPrepPageWrite

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


namespace Pages
open Line.Build Cells.Setup.Frame
variable {δ : Type} {e : Codec γ} {y₀ : γ} {a' b' i' j' : α → ℕ}
variable {z : α → Build.Shape} {k' : α → Key} {u' : α → VecZ}
variable {b K L H M' : ℕ}

variable {s : Build.Shape} {u : VecZ} {flip slope : Bool}
open Sorting

def orderBudget (N t : ℕ) := 3*(t+t+9)*limit N

theorem orderTimeLe {t : ℕ} (h : admitted N s) :
    orderTime (2^s.1) (2^s.2) t ≤ orderBudget N t :=
  (orderRate ..).trans (Nat.mul_le_mul_left _ h)

namespace Aux

abbrev Page := Array ℕ × Paired (Array ℕ)

def seq := Codec.unsigned.array 0
def rows := (seq.pair seq).plane (#[],#[])
def page := seq.pair rows
def blank : Page := (#[],#[])
def layout := page.plane blank

theorem seqSize : Measured seq := Measured.array FixedWidth.unsigned.measured 0
theorem rowsSize : Measured rows := Measured.plane (Measured.pair seqSize seq) (#[],#[])
theorem pageSize : Measured page := Measured.pair rowsSize seq
theorem layoutSize : Measured layout := Measured.plane pageSize blank

def job (s : Build.Shape) (u : VecZ) : Sorting.Job := ⟨2^s.1,2^s.2,u⟩
def data (s : Build.Shape) : Page :=
  ((job s 0).table true false,
    orders (2^s.1) (2^s.2) (fun u p ↦ (job s u).table false p))

def all (N : ℕ) := store N blank (fun _s ↦ data _s)
def budget (N : ℕ) := (precision N+3*limit N+4)*(3*limit N)+1
def charge (N : ℕ) := budget N + orderBudget N (budget N)+1
def total (N : ℕ) := shapeTime N (charge N)

theorem lenBound (h : admitted N s) (u : VecZ) (slope : Bool) :
    (job s u).len slope ≤ 3*limit N := by
  cases slope
  · exact h.trans (Nat.le_mul_of_pos_left _ (by decide))
  · change (2^s.2+1)*(2*2^s.1+2+1) ≤ _
    have ht : 2*2^s.1+2+1 ≤ 3*(2^s.1+1) := by omega
    refine (Nat.mul_le_mul_left _ ht).trans ?_
    rw [← Nat.mul_assoc,Nat.mul_comm _ 3,Nat.mul_assoc,Nat.mul_comm (2^s.2+1)]
    exact Nat.mul_le_mul_left _ h

theorem withinBudget (h : admitted N s) (u : VecZ) (slope : Bool) :
    Sorting.time (job s u) slope N ≤ budget N := by
  have hh := lenBound h u slope
  exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add_left hh _) _) hh)

theorem seqWriter (h : Grid W z) (v : V W.env u') (slope flip : Bool) :
    Emits W (fun x ↦ seq.pack ((job (z x) (u' x)).table slope flip))
      (fun x ↦ budget (W.N x)) := by
  have p : Params W.env (fun x ↦ job (z x) (u' x)) := ⟨h.a,h.b,v⟩
  exact (Sorting.writer p slope flip).emit.bound (fun _ _ ↦ withinBudget (h.allowed _) _ _)

end Aux
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
