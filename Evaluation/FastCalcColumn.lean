import FastCalcNormalize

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
variable {N s a b : α → ℕ} {k : ℕ} {z : α → Fraction}
variable {u : α → Vector VecZ k} {v : α → Fin k → VecZ}

theorem raw (t : F E z) (r : Roots E u) (d : ∀ i, V E (fun x ↦ v x i)) :
    V E (fun x ↦ Interp.raw k (z x) (Interp.table k (u x)) (v x)) := by
  unfold Interp.raw
  apply V.sum
  intro j
  have dot := V.dot d (v := fun x ↦ Interp.table k (u x) j) (r.table j)
  exact (dot.mul (t.vec.power j.val)).scaled (t.den.pow (k-j.val))

theorem interpolated (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (t : F E z) (r : Roots E u) (d : ∀ i, V E (fun x ↦ v x i)) :
    F E (fun x ↦ Interp.evaluate k (a x) (b x) (z x) (Interp.table k (u x)) (v x)) :=
  F.ratio (n := fun x ↦ b x + a x) (raw t r d) (shiftAdd hb ha)
    ((t.den.toNat.pow k).mul (Num.const k))

variable {src : α → Words.Vector} {h : Fin k → Fin Nodal.orders} {tail : α → Tail}

def Column (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders) (src : α → Words.Vector) :=
  ∀ i, V E (fun x ↦ src x (h i))

structure TwoColumns (E : α → ι → ℤ) (h : Fin k → Fin Nodal.orders) (tail : α → Tail) : Prop where
  plain : Column E h (fun x ↦ (tail x).plain)
  weighted : Column E h (fun x ↦ (tail x).weighted)

theorem Column.value (d : Column E h src) (g : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x)) (r : Roots E u)
    (t : F E z) (hz : ∀ x, 0 ≤ (z x).den) (level : Z E (fun x ↦ 2^levelIndex (z x))) :
    B E (fun x ↦ Interp.column k h (N x) (a x) (b x) (u x) (z x) (src x)) := by
  let v := fun x i ↦ src x (h i)
  exact ⟨interpolated (v := v) ha hb (g.normal t hz level) r d,
    (Num.const k).mul (V.mass (u := v) d)⟩

theorem TwoColumns.half {x₀ y₀ : α → Interp.Ball} {bank : α → Interp.Bank k}
    (d : TwoColumns E h tail) (g : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (r : Roots E (fun x ↦ (bank x).rot))
    (t : F E z) (hz : ∀ x, 0 ≤ (z x).den) (level : Z E (fun x ↦ 2^levelIndex (z x)))
    (hx : B E x₀) (hy : B E y₀) :
    B E (fun x ↦ Interp.half k h (N x) (a x) (b x) (bank x) (z x) (x₀ x) (y₀ x) (tail x)) :=
  (hx.product (d.plain.value g ha hb r t hz level)).plus
    (hy.product (d.weighted.value g ha hb r t hz level))

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
