import FastCalcVec

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g h : α → ℤ} {n m : α → ℕ}

structure F (E : α → ι → ℤ) (u : α → Series.Fraction) : Prop where
  re : Z E (fun x ↦ (u x).re)
  im : Z E (fun x ↦ (u x).im)
  den : Z E (fun x ↦ (u x).den)

namespace F
variable {u v : α → Series.Fraction}

theorem const (r : Series.Fraction) : F E (fun _ ↦ r) :=
  ⟨Z.const r.re,Z.const r.im,Z.const r.den⟩

theorem eq (a : F E u) (h : ∀ x, u x = v x) : F E v := (funext h) ▸ a

theorem select {p : α → Prop} [∀ x, Decidable (p x)]
    (hp : Z E (fun x ↦ if p x then 1 else 0)) (a : F E u) (b : F E v) :
    F E (fun x ↦ if p x then u x else v x) :=
  ⟨(Z.select hp a.re b.re).eq (fun x ↦ by by_cases h : p x <;> simp [h]),
    (Z.select hp a.im b.im).eq (fun x ↦ by by_cases h : p x <;> simp [h]),
    (Z.select hp a.den b.den).eq (fun x ↦ by by_cases h : p x <;> simp [h])⟩

theorem canonical (a : F E u) : F E (fun x ↦ Interp.canonical (u x)) := by
  have b : F E (fun x ↦ ⟨-(u x).re,-(u x).im,-(u x).den⟩) :=
    ⟨a.re.neg,a.im.neg,a.den.neg⟩
  exact select (a.den.equal (Z.const 0)) (const ⟨0,0,1⟩)
    (select (a.den.lt (Z.const 0)) b a)

theorem opposite (a : F E u) : F E (fun x ↦ Series.opposite (u x)) :=
  ⟨a.re.neg,a.im.neg,a.den⟩

theorem vec (a : F E u) : V E (fun x ↦ Interp.Ball.vec (u x)) := ⟨a.re,a.im⟩

theorem plus (a : F E u) (b : F E v) : F E (fun x ↦ Parts.plus (u x) (v x)) := by
  have l := a.canonical
  have r := b.canonical
  exact ⟨(l.re.mul r.den).add (r.re.mul l.den),(l.im.mul r.den).add (r.im.mul l.den),
    l.den.mul r.den⟩

theorem minus (a : F E u) (b : F E v) : F E (fun x ↦ Parts.minus (u x) (v x)) :=
  a.plus b.opposite

theorem product (a : F E u) (b : F E v) : F E (fun x ↦ Parts.timesQ (u x) (v x)) :=
  ⟨(a.vec.mul b.vec).re,(a.vec.mul b.vec).im,a.den.mul b.den⟩

theorem ratio {z : α → VecZ} (a : V E z) (b : Z E (fun x ↦ 2^n x)) (d : Num E m) :
    F E (fun x ↦ Transfer.ratio (n x) (m x) (z x)) := ⟨a.re,a.im,b.mul d.val⟩

theorem ratioZ {y z : α → VecZ} (a : V E y) (b : V E z) :
    F E (fun x ↦ Series.ratioZ (y x) (z x)) :=
  ⟨(a.re.mul b.re).add (a.im.mul b.im),(a.im.mul b.re).sub (a.re.mul b.im),
    (b.re.pow 2).add (b.im.pow 2)⟩

end F

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
