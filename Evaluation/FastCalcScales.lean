import FastCalcColumn

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series
variable {N s a b : α → ℕ} {u : α → Center.Scales} {r : α → Row}

structure Scales (E : α → ι → ℤ) (u : α → Center.Scales) : Prop where
  first : V E (fun x ↦ (u x).first)
  second : V E (fun x ↦ (u x).second)

theorem Scales.choose (t : Scales E u) (d : ℕ) :
    V E (fun x ↦ Center.choose (u x) d) := by
  by_cases h : d = 1
  · simpa only [Center.choose,h,ite_true] using t.first
  · simpa only [Center.choose,h,ite_false] using t.second

theorem Scales.twice {z : α → Digits.Code} {c : α → ℕ}
    (j : ∀ x, c x = extra ((z x).bound+(z x).bound+1))
    (v : V E (fun x ↦ (z x).eval (b x + c x)))
    (hb : Z E (fun x ↦ 2^b x)) (hc : Z E (fun x ↦ 2^c x)) :
    Scales E (fun x ↦ Center.twice (z x) (b x)) := by
  have he : c = fun x ↦ extra ((z x).bound+(z x).bound+1) := funext j
  subst c
  exact ⟨v.shrink hc,(v.mul v).shrink (shiftAdd hc (shiftAdd hb hc))⟩

theorem twoExtra (ha : Z E (fun x ↦ 2^a x)) : Z E (fun x ↦ 2^(a x + 2)) :=
  shiftAdd (b := fun _ ↦ 2) ha (Z.const (2^2))

theorem Scales.ball (t : Scales E u) (h : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hm : Num E m) (d : ℕ) :
    B E (fun x ↦ Interp.scaleBall (N x) (m x) (a x) d (u x)) := by
  have size := ((Num.const 9).mul h.grid).mul hm
  exact ⟨F.ratio (n := fun x ↦ a x + 2) (t.choose d) (twoExtra ha) (Num.const 1),
    ((size.mul (Num.const 1)).pow d).add (Num.const 1)⟩

theorem LineData.index (t : LineData E r) (i : Num E n) :
    Num E (fun x ↦ Line.index (r x) (n x)) := t.start.add (t.step.mul i)

theorem Scales.nearest (t : Scales E u) (h : Grid E N s) (l : LineData E r)
    (i : Num E n) (p : Bool) (d : ℕ) :
    V E (fun x ↦ Center.nearestTerm (u x) (N x) (s x) (Level.denominator (N x))
      (r x) p d (n x)) := by
  have j := l.index i
  have v := (h.phase j (l.base.add (l.delta.mul i.val))).component d
  cases p
  · exact (t.choose d).divideRound v (Num.const 1) (Num.const 1)
  · exact (t.choose d).divideRound v j h.root

theorem Scales.inverseStep (t : Scales E u) (h : Grid E N s) (l : LineData E r)
    (ha : Z E (fun x ↦ 2^a x)) (d : ℕ) (left : Bool) :
    B E (fun x ↦ Interp.inverseStep (N x) (s x) d (a x) (u x) (r x) left) := by
  have v := h.phase l.step l.delta
  have z := t.ball h ha h.grid d
  cases left
  · exact z.product (B.recip (v.component d))
  · exact z.product (B.recip (v.neg.component d))

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
