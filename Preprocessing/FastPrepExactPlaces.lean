import FastPrepExactBelow

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor
set_option maxHeartbeats 230000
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

def places (l a : ℕ) (u : Digits.Code) :=
  Nat.clog 2 ((below l u).sqrt / a + 1)

theorem placesTest (hn : 0 < l) (hu : CyclicRow.Exact l u x') (ha : 0 < a) (i : ℕ) :
    places l a u ≤ i ↔ x' ≤ (↑((2^i*a)^2:ℕ):ℝ) := by
  rw [places,Nat.clog_le_iff_le_pow (by decide : 1 < 2),← Nat.lt_iff_add_one_le,
    Nat.div_lt_iff_lt_mul ha,Nat.sqrt_lt,← pow_two]
  exact belowTest hn hu (by positivity)

theorem placesEq (hn : 0 < l) (hu : CyclicRow.Exact l u x') (ha : 0 < a) :
    CyclicRow.bits l a u = places l a u := by
  apply CyclicRow.firstEq
  · intro i
    rw [CyclicRow.leEq hn hu (CyclicRow.natural l _),placesTest hn hu ha]
  · rw [placesTest hn hu ha]
    have hc := (Cert.good hu).bounded
    rw [Complex.norm_real,Real.norm_eq_abs] at hc
    apply (le_abs_self x').trans (hc.trans _)
    have h := (Nat.le_pow_clog (by decide : 1 < 2) (u.bound+1)).trans
      (Nat.le_mul_of_pos_right _ ha)
    have he := (Nat.le_succ _).trans h
    exact_mod_cast he.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)

theorem guardUnit (h : Num (env W) n) (l : ℕ) :
    Shift (env W) (fun x ↦ guardBits l (n x)) :=
  (scale (h.add (Num.const 1)) (4*l)).add (Shift.const 2)

theorem belowValue (h : Generator W u') (l : ℕ) :
    Num (env W) (fun x ↦ below l (u' x)) := by
  have b := guardUnit (h.bound.add h.bound) l
  exact (((h.eval _ b).re.sub (Z.const 2)).div b.val).toNat

theorem placeUnit (h : Generator W u') (hd : Num (env W) d) (l : ℕ) :
    Shift (env W) (fun x ↦ places l (d x) (u' x)) := by
  have t := ((squareRoot (belowValue h l)).div hd).add (Num.const 1)
  exact shiftUnit (clog t) (sizedLog t)

theorem bitUnit (h : Generator W u') (hd : Num (env W) d) (hn : 0 < l)
    (hx : ∀ x, ∃ z, CyclicRow.Exact l (u' x) z) (hp : ∀ x, 0 < d x) :
    Shift (env W) (fun x ↦ CyclicRow.bits l (d x) (u' x)) := by
  apply (placeUnit h hd l).val.eq
  intro x
  obtain ⟨z,hz⟩ := hx x
  simp only [placesEq hn hz (hp x)]
end Algebraic
end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
