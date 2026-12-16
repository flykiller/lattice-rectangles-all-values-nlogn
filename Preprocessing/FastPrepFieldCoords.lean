import FastPrepFieldRounding

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 128000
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

variable {ι : Type} {E : α → ι → ℤ} {v' : α → Series.Fraction} {p' : α → VecZ}
attribute [local irreducible] Words.boxBits Words.boxSigned Catalogue.weights
  Catalogue.arrange Direction.store Direction.table
namespace Components

theorem coord (a : Num E (fun x ↦ 2^a' x)) (h : Z E f) :
    F E (fun x ↦ Catalogue.coord (a' x) (f x)) :=
  dyadic (n := a') (a.val.eq (by intro; simp only [Nat.cast_pow,Nat.cast_ofNat]))
    (u' := fun x ↦ (f x,0)) ⟨h,Z.const 0⟩

theorem retained (h : Num W.env W.N) (v : F W.env v') :
    Flag W.env (fun x ↦ Catalogue.retained (W.N x) (v' x)) := by
  have t := ((v.canonical.re.abs.mul (Z.const 512)).mul ((Scale.radius h).val.pow 2))
  apply (v.canonical.den.lt t).eq
  intro x
  simp only [Catalogue.retained,decide_eq_true_eq]

theorem component (a : V E p') (i : Fin 3) : Z E (fun x ↦ ![1,(p' x).1,(p' x).2] i) := by
  fin_cases i
  · exact Z.const 1
  · exact a.re
  · exact a.im

theorem masked (h : Num W.env W.N) (v : F W.env v') (a : V W.env p') (i : Fin 3) :
    F W.env (fun x ↦ Catalogue.masked (W.N x) (v' x) i (p' x)) := by
  have g : F W.env (fun x ↦ Parts.integer (![1,(p' x).1,(p' x).2] i)) :=
    ⟨component a i,Z.const 0,Z.const 1⟩
  exact F.select (retained h v) g (F.const (Parts.integer 0))

end Components

structure Params (W : World α) (z : α → Build.Shape) (k' : α → Key) : Prop where
  grid : Grid W z
  left : V W.env (fun x ↦ (k' x).1)
  right : V W.env (fun x ↦ (k' x).2)

namespace Params

theorem extend (h : Params W z k') (v : Extends U W q) :
    Params U (fun y ↦ z (q y)) (fun y ↦ k' (q y)) :=
  ⟨h.grid.extend v,⟨v.scalar h.left.re,v.scalar h.left.im⟩,
    ⟨v.scalar h.right.re,v.scalar h.right.im⟩⟩

theorem value (h : Params W z k') (a : V W.env p') :
    F W.env (fun x ↦ Catalogue.value (W.N x) (z x) (k' x) (p' x)) := by
  have hb : Shift W.env (fun x ↦ Box.bits (W.N x)) := Scale.fine h.grid.input
  have u := Components.dyadic hb h.left
  have v := Components.dyadic hb h.right
  have z₁ := Components.coord (a' := fun x ↦ (z x).1) h.grid.a a.re
  have z₂ := Components.coord (a' := fun x ↦ (z x).2) h.grid.b a.im
  exact (u.plus (v.product z₂)).plus z₁

theorem marked (h : Params W z k') (a : V W.env p') :
    Flag W.env (fun x ↦ Catalogue.marked (W.N x) (z x) (k' x) (p' x)) :=
  Sorting.flagNeg (Components.retained h.grid.input (h.value a))

end Params
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
