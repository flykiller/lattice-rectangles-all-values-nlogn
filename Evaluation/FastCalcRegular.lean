import FastCalcCoefficient

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s : α → ℕ} {k : ℕ} {T : α → Regular.Bank} {r : α → Row}
variable {v : α → Array ℕ} {y z u t : α → Interp.Ball}
open Regular

def Powers (E : α → ι → ℤ) (k : ℕ) (v : α → Array ℕ) :=
  ∀ i ≤ k, Num E (fun x ↦ (v x).getD i 0)

theorem inner (i : ℕ) (hi : i < k) (p : Powers E k v) (a : B E y) (b : B E z)
    (hu : B E u) (ht : B E t) :
    B E (fun x ↦ innerZ (v x) (y x) (z x) (u x) (t x) i) := by
  unfold innerZ
  apply B.sum
  intro j hj
  have g := ((b.power j).product (a.power (i-j))).product (B.const (natZ (i.choose j)))
  have l := hu.product (B.nat (p j (by omega)))
  have r := ht.product (B.nat (p (j+1) (by omega)))
  exact g.product (l.plus r)

theorem Coeff.series (d : Coeff E k T) (p : Powers E k v) (a : B E y) (b : B E z)
    (hu : B E u) (ht : B E t) :
    B E (fun x ↦ Regular.series k (T x).data (v x) (y x) (z x) (u x) (t x)) := by
  unfold Regular.series
  apply B.sum
  intro i hi
  exact (d.data i hi).product (inner i hi p a b hu ht)

theorem Coeff.phase (d : Coeff E k T) (h : Grid E N s) (i : Num E n) (j : Z E f) :
    B E (fun x ↦ phaseZ (N x) (s x) (n x) (f x) (T x)) := by
  have g : B E (fun x ↦ ⟨(T x).scale,8⟩) := ⟨d.scale,Num.const 8⟩
  exact g.product (B.vec (h.phase i j))

theorem Coeff.evaluate (d : Coeff E k T) (h : Grid E N s) (l : LineData E r)
    (q : Powers E k v) (p : Bool) :
    B E (fun x ↦ Regular.evaluate k (N x) (s x) p (r x) (v x) (T x)) :=
  d.series q (d.phase h l.start l.base) (d.phase h l.step l.delta)
    (h.weight l.start p) (h.slope l p)

theorem Coeff.row (d : Coeff E k T) (h : Grid E N s) (l : LineData E r)
    (q : Powers E k v) {left right : α → Series.Fraction}
    (a : F E left) (b : F E right) (w p : Bool) :
    F E (fun x ↦ Regular.row k (N x) (s x) w p (T x)
      (.row (r x) (v x) (left x,right x))) := by
  have t := (d.evaluate h l q p).out
  cases w
  · exact b.opposite.plus t
  · exact a.plus t

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
