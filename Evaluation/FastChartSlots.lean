import FastFieldCore

namespace Rectangles.Analysis.Digits.Fast
namespace Transfer
def localSize (N u : ℕ) := max (512*Short.radius N^2) u

def rep (N m a : ℕ) :=
  let v := 16*N.sqrt*m
  (a*2^Nat.clog 2 ((3*N+1)/2+1)+v-1)/v

end Transfer

namespace Level
open Transfer
def slots (N d : ℕ) := 16*N.sqrt*localSize N d

end Level
end Rectangles.Analysis.Digits.Fast
