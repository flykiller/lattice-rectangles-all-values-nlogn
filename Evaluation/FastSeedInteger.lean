import FastFieldCore

/- Executable definitions shared by the error and bit-width proofs. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Line.ZTransform
def shrink (D : ℤ) (v : VecZ) : VecZ := (nearest v.1 D,nearest v.2 D)

end Line.ZTransform

namespace Seeds
open Line.ZTransform
structure Arc where
  power : ℕ
  sign : ℤ
  acc : ℤ

def arc (b D k : ℕ) :=
  k.fold (fun j _ (s : Arc) =>
    ⟨s.power*b*b,-s.sign,s.acc + s.sign * (↑(D / (s.power*(2*j+1))) : ℤ)⟩)
    ⟨b,1,0⟩

def piNum (k : ℕ) :=
  let D := 2^(2*k)
  4*((arc 2 D k).acc + (arc 3 D k).acc)

def steps (H : ℕ) := 3*(H+80)

def linearDigit (k : ℕ) (p c : ℤ) (d : ℕ) : ℤ :=
  (p*c*2^k) / (2^(2*(k+10))*(d:ℤ))

def initial (k : ℕ) (p : ℤ) (axis : Bool) (c : ℤ) (d : ℕ) : ℤ × ℤ :=
  let v := linearDigit k p c d
  let D := (2:ℤ)^(2*k)
  if axis then (D,v) else (D+v,0)

def iterate (D : ℤ) (a : VecZ) (i : ℕ) :=
  i.fold (fun _ _ x => shrink D (times x x)) a

def start (H : ℕ) (p : ℤ) (axis : Bool) (c : ℤ) (d : ℕ) :=
  initial (steps H) p axis c d

def digit (H : ℕ) (p : ℤ) (axis : Bool) (c : ℤ) (d : ℕ) :=
  let k := steps H
  let D := (2:ℤ)^(2*k)
  let a := start H p axis c d
  shrink (2^(2*k-H)) (iterate D a k)

def common (H : ℕ) := piNum (steps H + 10)

end Seeds

end Rectangles.Analysis
