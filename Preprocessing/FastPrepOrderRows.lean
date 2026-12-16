import FastPrepSortRead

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

abbrev Paired (γ : Type) := Array (Array (γ × γ))

def orders (a b : ℕ) (f : VecZ → Bool → γ) : Paired γ :=
  Array.ofFn fun i : Fin (b+1) ↦
    axisStore (a+1) fun j ↦ Line.both (f ((i.val:ℤ)+1,j))

def orderTime (a b t : ℕ) := arrTime (b+1) (arrTime (axisCount (a+1)) (t+t+1))
def orderSize (a b t : ℕ) := arrLen (b+1) (arrLen (axisCount (a+1)) (t+t+1))

theorem writeOrders {f' : α → VecZ → Bool → γ} (me : Measured e)
    (y₀ : γ) (ha : Num W.env a') (hb : Num W.env b')
    (step : ∀ {β : Type} {U : World β} {q : β → α} {c : β → VecZ}, Extends U W q →
      V U.env c → (∀ y, c y ∈ directions (a' (q y)) (b' (q y))) →
      ∀ p : Bool, Emits U (fun y ↦ e.pack (f' (q y) (c y) p)) (fun y ↦ t (q y))) :
    Emits W (fun x ↦ ((e.pair e).plane (y₀,y₀)).pack (orders (a' x) (b' x) (f' x)))
      (fun x ↦ orderTime (a' x) (b' x) (t x)) := by
  let d := e.pair e
  have hm : Measured d := Measured.pair me e
  unfold orders orderTime
  apply Emits.tabulate (Measured.array hm (y₀,y₀)) (hb.add (Num.const 1))
  intro β U q i v hi ht
  apply Emits.axis (t := fun y ↦ t (q y)+t (q y)+1) hm ((v.number ha).add (Num.const 1))
  intro δ V' r j u hj hu
  let c := fun x ↦ ((i (r x):ℤ)+1,j x)
  have hc : V V'.env c := ⟨(u.number hi).val.add (Z.const 1),hj⟩
  have hs : ∀ x, c x ∈ directions (a' (q (r x))) (b' (q (r x))) := by
    intro x
    have hh := ht (r x)
    have hy := hu x
    rw [axisZ,Finset.mem_Icc] at hy
    simp only [c,directions,Finset.mem_product,Finset.mem_Icc]
    omega
  have g := step (u.trans v) hc hs
  exact Emits.join (a' := fun x ↦ f' (q (r x)) (c x) false) (g false) me (g true)

end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
