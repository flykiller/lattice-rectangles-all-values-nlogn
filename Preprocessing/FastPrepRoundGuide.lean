import FastPrepRoundError

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 370000
open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}


variable {d : α → ℕ} {u' v' : α → Digits.Code} {z : α → ℂ}
open Line.ZTransform


namespace Algebraic
open Nodal (orders)
variable {l : ℕ} {u v : Digits.Code} {x' y' : ℝ} {a' : α → PairZ}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

namespace Rounding
variable {s : ℤ} {M' : ℕ}

theorem compare (hn : 0 < l) (hu : CyclicRow.Exact l u x') (hv : CyclicRow.Exact l v y')
    (hs : |s| ≤ (span m:ℤ)) :
    let b := bits l m u v
    s*(v.eval b).1-2*(u.eval b).1 ≤ (slack m:ℤ) ↔ (s:ℝ)*y' ≤ 2*x' := by
  let b := bits l m u v
  have he := abs_le.mp (error hu hv hs b)
  have heq : s*(v.eval b).1-2*(u.eval b).1 ≤ (slack m:ℤ) ↔
      (s:ℝ)*(v.eval b).1-2*(u.eval b).1 ≤ (slack m:ℝ) := by
    exact_mod_cast Iff.rfl
  apply heq.trans
  constructor
  · intro h
    by_contra! hlt
    have hg : 4*(slack m:ℝ) ≤ ((s:ℝ)*y'-2*x')*2^b := gap hn hu hv hs hlt
    have hp : (0:ℝ) < slack m := by unfold slack; positivity
    linarith only [h,he.1,hg,hp]
  · intro h
    have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (show (0:ℝ) ≤ 2^b by positivity)
    linarith only [he.2,hh]

theorem test (hn : 0 < l) (hu : CyclicRow.Exact l u x') (hv : CyclicRow.Exact l v y')
    (hy : 0 < y') (hs : |s| ≤ (m:ℤ)+2) :
    let b := bits l m u v
    s*(2*(v.eval b).1) ≤ 2*(u.eval b).1+(v.eval b).1+(slack m:ℤ) ↔ s ≤ round (x'/y') := by
  have ht : |2*s-1| ≤ (span m:ℤ) := by
    have := abs_le.mp hs
    rw [abs_le,span]
    omega
  have hf := compare hn hu hv ht
  dsimp only at hf ⊢
  rw [← show (2*s-1)*(v.eval (bits l m u v)).1-2*(u.eval (bits l m u v)).1 ≤ (slack m:ℤ) ↔
      s*(2*(v.eval (bits l m u v)).1) ≤
        2*(u.eval (bits l m u v)).1+(v.eval (bits l m u v)).1+(slack m:ℤ)
      from by constructor <;> intro <;> linarith,
    hf,round_eq,Int.le_floor,← sub_le_iff_le_add,le_div_iff₀ hy]
  push_cast
  constructor <;> intro <;> linarith

theorem equal (hn : 0 < l) (hu : CyclicRow.Exact l u x') (hv : CyclicRow.Exact l v y')
    (hy : 0 < y') (hm : |x'/y'| ≤ (m:ℝ)) :
    rounded l m u v = CyclicRow.nearest l u v m := by
  rw [CyclicRow.nearestEq hn hu hv hy m hm]
  let z := round (x'/y')
  have hz : |z| ≤ (m:ℤ)+1 := by
    have h : |(z:ℝ)| ≤ (m:ℝ)+1 := by
      have hh := abs_le.mp hm
      have hr : |x'/y'-(z:ℝ)| ≤ 1/2 := abs_sub_round _
      rw [abs_le] at hr ⊢
      constructor <;> linarith only [hh,hr]
    exact_mod_cast h
  have hh := (test hn hu hv hy (show |z| ≤ (m:ℤ)+2 by omega)).mpr le_rfl
  have ht : |z+1| ≤ (m:ℤ)+2 := (abs_add_le ..).trans (by rw [abs_one]; omega)
  have hg := lt_of_not_ge (mt (test hn hu hv hy ht).mp (by change ¬ z+1 ≤ z; omega))
  let a := (u.eval (bits l m u v)).1
  let c := (v.eval (bits l m u v)).1
  have hp : 0 < 2*c := by
    rw [add_mul,one_mul] at hg
    exact pos_of_lt_add_right (hh.trans_lt hg)
  change (2*a+c+(slack m:ℤ))/(2*c) = z
  exact le_antisymm (Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hp).mpr hg))
    ((Int.le_ediv_iff_mul_le hp).mpr hh)
end Rounding
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
