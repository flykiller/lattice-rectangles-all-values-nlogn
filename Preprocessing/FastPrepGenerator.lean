import FastPrepRounded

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


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


structure Generator (W : World α) (u : α → Digits.Code) : Prop where
  bound : Num (env W) (fun x ↦ (u x).bound)
  eval : Approx (env W) u

namespace Generator

theorem num (hn : Num (env W) n) : Generator W (fun x ↦ Digits.num (n x)) :=
  ⟨hn,Approx.number hn⟩

theorem imag (W : World α) : Generator W (fun _ ↦ Digits.imag) :=
  ⟨Num.const 1,fun _ hb ↦ ⟨Z.const 0,hb.val⟩⟩

theorem pi (W : World α) : Generator W (fun _ ↦ Series.piCode) :=
  ⟨Num.const 4,piCode⟩

theorem neg (hu : Generator W u') : Generator W (fun x ↦ Digits.neg (u' x)) :=
  ⟨hu.bound,hu.eval.neg⟩

theorem add (hu : Generator W u') (hv : Generator W v') :
    Generator W (fun x ↦ Digits.add (u' x) (v' x)) :=
  ⟨hu.bound.add hv.bound,hu.eval.add hv.eval⟩

theorem sub (hu : Generator W u') (hv : Generator W v') :
    Generator W (fun x ↦ Digits.sub (u' x) (v' x)) := hu.add hv.neg

theorem mul (hu : Generator W u') (hv : Generator W v') :
    Generator W (fun x ↦ Digits.mul (u' x) (v' x)) :=
  ⟨hu.bound.mul hv.bound,hu.eval.mul hv.eval
    (extraShift ((hu.bound.add hv.bound).add (Num.const 1)))⟩

theorem inv (hu : Generator W u') (hn : Num (env W) n) :
    Generator W (fun x ↦ Digits.inv (n x) (u' x)) :=
  ⟨hn,hu.eval.inv (extraShift (((Num.const 2).mul hn).mul hn))⟩

theorem divide (hu : Generator W u') (hn : Num (env W) n) :
    Generator W (fun x ↦ Digits.divide (u' x) (n x)) :=
  hu.mul ((num hn).inv (Num.const 1))

theorem approx (hu : Generator W u') (hn : Num (env W) n) (hs : Scale.Sized W n) :
    V (env W) (fun x ↦ (u' x).eval (n x)) :=
  hu.eval _ (shiftUnit hn hs)

end Generator
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
