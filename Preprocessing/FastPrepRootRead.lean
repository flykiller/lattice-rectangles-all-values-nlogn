import FastPrepRoot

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
namespace Frame
variable {e : Codec γ} {A : α → Array γ}


def HasRoot (X : Frame α) :=
  ∀ x, X.Sound x → X.data x (X.slot 0 x) = ((X.N x).sqrt:ℤ)

theorem rootSaved (X : Frame α) : X.rooted.HasRoot :=
  fun _ _ ↦ Function.update_self _ _ _

theorem beforeInput (X : Frame α) (n : α → ℕ) : Num (X.before n).env X.N := by
  have ha : (X.before n).Field (fun _ ↦ 9) (fun x ↦ (X.N x:ℤ)) := by
    refine ⟨⟨1,?_⟩,?_⟩
    · intro x _
      simp only [before,Nat.one_mul]
      exact RegularCount.scalarNat (precisionBound _)
    · intro x m w M hx
      obtain ⟨hs,rfl,_,hh,_⟩ := hx
      have hh' := hs.room
      have hn := hs.large
      unfold divisionSpace at hh'
      exact ⟨by omega,by rw [Int.cast_natCast,hh]⟩
  exact ha.num (Num.const _)

theorem beforeBase (X : Frame α) (n : α → ℕ) :
    Num (X.before n).env (fun x ↦ base (X.N x)) := by
  have h := X.beforeInput n
  exact (((Num.const 2).mul h).add (Num.const 2)).add (h.div (Num.const 2))

theorem HasRoot.read (h : X.HasRoot) (hn : ∀ x, X.Sound x → base (X.N x) < n x) :
    Num (X.before n).env X.limit :=
  beforeIndex (X.beforeBase n) (X.beforeInput n) (fun _ ↦ Nat.sqrt_le_self _)
    (fun x hx ↦ ⟨le_rfl,hn x hx⟩) h

theorem HasRoot.atDirectory (h : X.HasRoot)
    (hn : ∀ x, X.Sound x → divisionSpace (X.N x) ≤ n x) : Num (X.before n).env X.limit := by
  apply h.read
  intro x hx
  have := hx.large
  have := (baseBelow _).trans (hn x hx)
  omega

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
