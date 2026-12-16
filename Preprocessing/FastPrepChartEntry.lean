import FastPrepChartShape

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


namespace Charts
variable {ι : Type} {E : α → ι → ℤ}
variable {u' v' : α → VecZ} {a' D' : α → ℤ} {m' s' l' r' : α → ℕ}
variable {C' : α → ChartZ}
open Cells.Setup.Frame

variable {C : ChartZ} {D d l b : ℕ} {d' e' i' j' : α → ℕ}
open Transfer

theorem scaleBounds (hn : 2^32 ≤ N) (hi : i < N.sqrt/d) :
    0 < localSize N d ∧ localSize N d ≤ 2*N.sqrt ∧ (i+1)*d ≤ N.sqrt := by
  have hd : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,Nat.div_zero] at hi
    omega
  have he := (Nat.le_div_iff_mul_le hd).mp hi
  have hh : d ≤ N.sqrt := (Nat.le_mul_of_pos_left d (Nat.succ_pos i)).trans he
  exact ⟨hd.trans_le (le_max_right _ _),max_le (scaleFacts hn).1 (by omega),he⟩

theorem localNum (g : Cubes.Grid W) (hd : Num W.env d') :
    Num W.env (fun x ↦ localSize (W.N x) (d' x)) :=
  Route.localSize (Scale.sizes g.input g.root (Num.const 0)).grid hd

theorem slots (g : Cubes.Grid W) (hd : Num W.env d') :
    Num W.env (fun x ↦ Level.slots (W.N x) (d' x)) :=
  ((Num.const 16).mul g.root).mul (localNum g hd)

theorem sample (g : Cubes.Grid W) (hd : Num W.env d') (hj : Num W.env j') :
    Num W.env (fun x ↦ rep (W.N x) (localSize (W.N x) (d' x)) (j' x)) :=
  (((hj.mul (Scale.denominator g.input)).add (slots g hd)).sub (Num.const 1)).div (slots g hd)

structure Job (W : World α) (s' m' l' r' : α → ℕ) : Prop extends Input W s' m' where
  input : Num W.env W.N
  start : Num W.env l'
  stop : Num W.env r'
  bound : ∀ x, m' x ≤ 2*(W.N x).sqrt

theorem job (g : Cubes.Grid W) (hl : ∀ x, 2^32 ≤ W.N x)
    (hd : Num W.env d') (he : Num W.env e') (hi : Num W.env i') (hj : Num W.env j')
    (ht : ∀ x, i' x < (W.N x).sqrt / d' x) :
    Job W (fun x ↦ rep (W.N x) (localSize (W.N x) (d' x)) (j' x))
      (fun x ↦ localSize (W.N x) (d' x))
      (fun x ↦ (i' x+1)*d' x/e' x*e' x) (fun x ↦ (i' x+1)*d' x) := by
  have b := fun x ↦ scaleBounds (hl x) (ht x)
  have hc := ((hi.add (Num.const 1)).mul hd)
  exact ⟨⟨(Scale.sizes g.input g.root (sample g hd hj)).grid,localNum g hd,
    fun x ↦ (b x).1,hl⟩,g.input,(hc.div he).mul he,hc,fun x ↦ (b x).2.1⟩

end Charts
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
