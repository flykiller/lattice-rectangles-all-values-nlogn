import FastPrepReduceStep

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


namespace Reduction
open TransferWidth (Scalar)
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' d : α → ℕ}
variable {a₀ D₀ : ℤ} {u₀ v₀ : VecZ} {L H : ℕ}

structure State where
  u : VecZ
  v : VecZ
  done : Bool

def shear (a D : ℤ) (m : ℕ) (u v : VecZ) : VecZ :=
  let k := Strip.pivotInt a D m u v
  (v.1-k*u.1,v.2-k*u.2)

def finish (a D : ℤ) (m : ℕ) (u w : VecZ) :=
  decide (3*Strip.normZ a D m u ≤ 4*Strip.normZ a D m w)

def tick (a D : ℤ) (m : ℕ) (s : State) : State :=
  let w := shear a D m s.u s.v
  if s.done then s
  else if finish a D m s.u w then ⟨s.u,w,true⟩
  else ⟨w,(-s.u.1,-s.u.2),false⟩

def run (a D : ℤ) (m i : ℕ) (u v : VecZ) :=
  (tick a D m)^[i] ⟨u,v,false⟩

theorem frozen (a D : ℤ) (m i : ℕ) (u v : VecZ) :
    (tick a D m)^[i] ⟨u,v,true⟩ = ⟨u,v,true⟩ :=
  Function.iterate_fixed (by simp only [tick,ite_true]) i

theorem same (a D : ℤ) (m i : ℕ) (u v : VecZ) :
    ((run a D m i u v).u,(run a D m i u v).v) = Strip.reduceInt a D m i u v := by
  induction i generalizing u v with
  | zero => rfl
  | succ i ih =>
    rw [run,Function.iterate_succ_apply,Strip.reduceInt]
    by_cases h : 3*Strip.normZ a D m u ≤ 4*Strip.normZ a D m (shear a D m u v)
    · simp only [tick,Bool.false_eq_true,ite_false,finish,decide_eq_true h,ite_true,frozen]
      exact (ite_eq_left h).symm
    · simp only [tick,Bool.false_eq_true,ite_false,finish,decide_eq_false h]
      exact (ih _ _).trans (ite_eq_right h).symm

def state (a D : ℤ) (m i : ℕ) := run a D m i (0,-1) (1,0)

theorem step (a D : ℤ) (m i : ℕ) : state a D m (i+1) = tick a D m (state a D m i) :=
  Function.iterate_succ_apply' ..

end Reduction
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
