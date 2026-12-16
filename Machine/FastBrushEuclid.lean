import FastBrushPoles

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
namespace Euclid
variable {d' r b u v : ℕ} {A B H : α → ℕ}

def step (z : ℕ × ℕ) :=
  if z.1 = 0 then z else
    let r := z.2%z.1
    if r = 0 then (0,z.1) else (z.1%r,r)

def state (u v j : ℕ) := step^[j] (u,v)

theorem atZero (v j : ℕ) : state 0 v j = (0,v) :=
  Function.iterate_fixed (show step (0,v) = (0,v) by simp [step]) _

theorem done (u v j : ℕ) : (state u v j).2 = TwoPass.euclid j u v := by
  induction j generalizing u v with
  | zero => rfl
  | succ j ih =>
    rw [state,Function.iterate_succ_apply,TwoPass.euclid]
    by_cases hz : u = 0
    · subst u
      rw [step]
      simp only [ite_true,show (step^[j]) (0,v) = (0,v) from atZero v j]
    · rw [step,ite_eq_right hz,ite_eq_right hz]
      dsimp only
      by_cases hr : v%u = 0
      · simp only [hr,ite_true,show (step^[j]) (0,u) = (0,u) from atZero u j]
      · rw [ite_eq_right hr,ite_eq_right hr]
        exact ih _ _

theorem stays {z : ℕ × ℕ} (ha : z.1 < b) (hb : z.2 < b) :
    (step z).1 < b ∧ (step z).2 < b := by
  rw [step]
  split
  · exact ⟨ha,hb⟩
  · next hz =>
    dsimp only
    split
    · exact ⟨by omega,ha⟩
    · next hr =>
      have ht := Nat.mod_lt z.2 (Nat.pos_of_ne_zero hz)
      exact ⟨(Nat.mod_lt _ (Nat.pos_of_ne_zero hr)).trans (ht.trans ha),ht.trans ha⟩

theorem bound (hu : u < b) (hv : v < b) (j : ℕ) :
    (state u v j).1 < b ∧ (state u v j).2 < b := by
  induction j with
  | zero => exact ⟨hu,hv⟩
  | succ j ih =>
    rw [state,Function.iterate_succ_apply']
    exact stays ih.1 ih.2

def encode (b : ℕ) (z : ℕ × ℕ) := b*z.1+z.2
def word (b u v j : ℕ) := encode b (state u v j)

theorem short (hu : u < b) (hv : v < b) (j : ℕ) : word b u v j < b*b :=
  Canopy.packedLt (bound hu hv j).2 (bound hu hv j).1

theorem read (hu : u < b) (hv : v < b) (j : ℕ) :
    word b u v j / b = (state u v j).1 ∧ word b u v j % b = (state u v j).2 :=
  Ledger.Group.Counter.unpack (bound hu hv j).2

end Euclid
end Brush
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
