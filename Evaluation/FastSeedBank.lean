import FastSeedCode

/- Executable definitions shared by the error and bit-width proofs. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Digits.Fast.Interp
def roots (n a : ℕ) : Vector VecZ n :=
  Vector.ofFn fun i : Fin n => (Digits.inv 1 (Digits.phase n i.val)).eval a

end Digits.Fast.Interp

namespace Digits.Fast.Regular
open Level
def common (N : ℕ) := divide (mul (num 2) Series.piCode) (9*denominator N*denominator N)

def build (n N a b : ℕ) (v : Fin n → VecZ) : Bank :=
  let u := Interp.roots n a
  ⟨Transfer.ratio a 1 ((common N).eval a),Array.ofFn (coefficient n N a b v u)⟩

end Digits.Fast.Regular

namespace Digits.Fast.Center
open Line.ZTransform
structure Scales where
  first : VecZ
  second : VecZ

def base (g : ℕ) := mul (num g) (inv 1 (mul (num 2) Series.piCode))

def twice (a : Code) (B : ℕ) : Scales :=
  let g := extra (a.bound+a.bound+1)
  let h := B+g
  let v := a.eval h
  ⟨shrink (2^g) v,shrink (2^(g+h)) (times v v)⟩

def size (N m : ℕ) := 9*Level.denominator N*m

def prepare (N m b : ℕ) := twice (base (size N m)) (b+2)

def choose (a : Scales) (d : ℕ) := if d = 1 then a.first else a.second

end Digits.Fast.Center

namespace Digits.Fast.Interp
def scaleBall (N m a d : ℕ) (u : Center.Scales) : Ball :=
  ⟨Transfer.ratio (a+2) 1 (Center.choose u d),
    (Center.size N m * 1)^d+1⟩

end Digits.Fast.Interp

namespace Digits.Fast.Fields
open Level
def build (n N a h : ℕ) (v : Fin n → VecZ) : Bank :=
  ⟨Regular.build n N a h v,
    Interp.scaleBall N (denominator N) a 1 (Center.prepare N (denominator N) a)⟩

end Digits.Fast.Fields

end Rectangles.Analysis
