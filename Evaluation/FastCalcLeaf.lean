import FastCalcCoords

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

open Series Parts Level
variable {N s b e : α → ℕ} {u v : α → Fraction} {z : α → Columns} {t : α → Slice} {k : ℕ}

theorem Grid.decode {l : α → ℕ} (h : Grid E N s) (i : Num E l) (hb : Z E (fun x ↦ 2^b x))
    (p : Bool) (a : V E (fun x ↦ (z x).1)) (c : V E (fun x ↦ (z x).2)) :
    F E (fun x ↦ decodeZ (N x) (l x) (b x) p (z x)) := by
  have y : F E (fun x ↦ if p then (Interp.rational 1 (N x).sqrt).out else integer 0) := by
    cases p
    · exact F.const (integer 0)
    · exact (B.rational (Num.const 1) h.root).out
  exact ((h.weight i p).out.product (F.dyadic a hb)).plus (y.product (F.dyadic c hb))

theorem blend (a : F E u) (c : F E v) (d j : ℕ) :
    F E (fun x ↦ blendZ (u x) (v x) d j) :=
  ((a.power j).product (c.power (d-j))).product (F.const (integer (d.choose j)))

def SliceData (E : α → ι → ℤ) (k : ℕ) (t : α → Slice) :=
  ∀ d < k, ∀ j ≤ d, V E (fun x ↦ (Level.item (t x) d j).1) ∧ V E (fun x ↦ (Level.item (t x) d j).2)

theorem SliceData.leaf (a : SliceData E k t) (h : Grid E N s) (i : Num E e)
    (hb : Z E (fun x ↦ 2^b x)) (p : Bool) :
    F E (fun x ↦ Parts.leaf k (N x) (s x) (e x) (b x) p (t x)) := by
  have l := h.block i
  obtain ⟨u,v⟩ := h.coords l
  unfold Parts.leaf
  dsimp only
  apply F.sum
  intro d hd
  apply F.sum
  intro j hj
  obtain ⟨ha,hc⟩ := a d hd j (by omega)
  exact (blend u v d j).product (h.decode (z := fun x ↦ Level.item (t x) d j) l hb p ha hc)

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
