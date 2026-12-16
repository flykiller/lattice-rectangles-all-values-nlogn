import FastPrepOrderProgram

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

theorem power (h : F E v') (k : ℕ) :
    F E (fun x ↦ Parts.powerQ (v' x) k) := by
  induction k with
  | zero => exact F.const (Parts.integer 1)
  | succ k ih => exact ih.product h

theorem dyadic (h : Shift E n) (v : V E u') :
    F E (fun x ↦ Parts.dyadic (n x) (u' x)) :=
  F.ratio v h.val (Num.const 1)

theorem encoded (h : Shift E n) (v : F E v') :
    V E (fun x ↦ Catalogue.encodeQ (n x) (v' x)) :=
  ⟨(v.canonical.re.mul h.val).round v.canonical.den,
    (v.canonical.im.mul h.val).round v.canonical.den⟩

theorem inverse (v : F E v') : F E (fun x ↦ Catalogue.invert (v' x)) :=
  F.ratioZ (y := fun x ↦ ((v' x).den,0)) (z := fun x ↦ ((v' x).re,(v' x).im))
    ⟨v.den,Z.const 0⟩ ⟨v.re,v.im⟩

theorem precise (u : Num W.env a') (v : Num W.env b') :
    Shift W.env (fun x ↦ Catalogue.preciseBits (a' x) (b' x)) := by
  have ht := ((u.add v).sub (Num.const 1)).div v
  obtain ⟨D,g⟩ := Scale.costOfLog ht
  have h := Scale.shift (((Scale.ceilLog ht).add (Num.const 1)).div (Num.const 2))
    (by
      refine ⟨D+1,?_⟩
      intro x hx
      rw [Nat.succ_mul]
      exact (Nat.div_le_self _ _).trans (Nat.add_le_add (g x hx) (precisionPos _)))
  exact h.val.eq (by intro; simp only [Catalogue.preciseBits,Catalogue.ceilRatio,
    Nat.cast_pow,Nat.cast_ofNat])

theorem norm (a : Num W.env a') (v : F W.env v') :
    Shift W.env (fun x ↦ Catalogue.normBits (a' x) (v' x)) :=
  precise ((a.pow 2).mul (((v.canonical.re.pow 2).add (v.canonical.im.pow 2)).toNat))
    (v.canonical.den.toNat.pow 2)

theorem rounded (h : Num W.env W.N) (v : F W.env v') (k g : ℕ) :
    F W.env (fun x ↦ Catalogue.rounded k (W.N x) g (v' x)) := by
  have hh := norm ((((Num.const 2).mul (Scale.radius h)).pow k).mul (Num.const g)) v
  exact dyadic hh (encoded hh (inverse v))

theorem boxUnit (h : Num W.env W.N) : Shift W.env (fun x ↦ Words.boxBits (W.N x)) := by
  have ht := Scale.unitOfLinear (Scale.box h Nodal.orders Build.Q) BSize.scaleFields.2.1
  apply ht.val.eq
  intro x
  rw [Catalogue.widthEq]

end Components
end Pages
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
