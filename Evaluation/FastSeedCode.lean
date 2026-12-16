import FastSeedInteger

/- Executable definitions shared by the error and bit-width proofs. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Digits
open Line.ZTransform Seeds
def extra (m : ℕ) := Nat.clog 2 (4*m+4)

def num (n : ℕ) : Code := ⟨n, fun B => (↑n*2^B,0)⟩

def mul (a b : Code) : Code :=
  ⟨a.bound*b.bound,fun B =>
    let g := extra (a.bound+b.bound+1)
    let H := B+g
    shrink (2^(g+H)) (times (a.eval H) (b.eval H))⟩

def recipZ (B H : ℕ) (v : VecZ) : VecZ :=
  let D := v.1^2+v.2^2
  (nearest (v.1*2^(H+B)) D,nearest (-v.2*2^(H+B)) D)

def inv (Q : ℕ) (a : Code) : Code :=
  ⟨Q,fun B =>
    let H := B+extra (2*Q*Q)
    recipZ B H (a.eval H)⟩

def phase (d k : ℕ) : Code := ⟨1,fun H =>
  digit H (common H) true (2*↑(k%d)) d⟩

def divide (a : Code) (n : ℕ) := mul a (inv 1 (num n))

end Digits

namespace Digits.Fast.Series
open Line.ZTransform
def piCode : Code := ⟨4,fun b => shrink (2^(b+12)) (Seeds.piNum (b+6),0)⟩

end Digits.Fast.Series

end Rectangles.Analysis
