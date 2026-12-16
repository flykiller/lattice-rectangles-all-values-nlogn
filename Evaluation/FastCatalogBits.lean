import FastFieldCore
import LineBitParams

namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line
def weight (n q : ℕ) (e : Fin 2) :=
  (List.ofFn fun i : Fin q => (Fields.inverseCoeff n e i.val).natAbs).sum + 1

def scale (N : ℕ) := (Nat.clog 2 (N+2)+9)/10

def gain (n q : ℕ) := max (Nat.clog 2 (weight n q 0)) (Nat.clog 2 (weight n q 1))

def width (n q N : ℕ) :=
  let v := 64+5*Nat.clog 2 (N+2)
  let p := (2*v+2)*(q+n+2)
  v + ((1+scale N)*n + gain n q + p + 1) + p + p

def sampleWidth (n N : ℕ) := Nat.clog 2 ((2*Short.radius N)^n*n)

def rowWidth (n N : ℕ) :=
  let p := Nat.clog 2 (N+2)
  (1+scale N)*n + Nat.clog 2 (2*n) + (p+3)*2 + 1 + p

def leafWidth (m n N : ℕ) :=
  (coeffBits N + Nat.clog 2 (N+2) + m + 2) + Nat.clog 2 (leafM N) + Nat.clog 2 n + 3 + 1

end Rectangles.Analysis.Digits.Fast.Catalogue
