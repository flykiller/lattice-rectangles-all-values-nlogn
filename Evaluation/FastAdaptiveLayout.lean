import FastReaderBounds
import FastAdaptiveSum
import FastRegDomain
import FastChartSize
import FastReaderCore
import FastPoleTables

namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Level

def snapCap (N t : ℕ) := 2*((t*t+t*t)*2^Box.bits N)+(t*t+t*t)

def phaseCap (N i u : ℕ) :=
  i*(2*(Nat.clog 2 (N+2))+69)*denominator N +
    (grid N*i+u*denominator N)*9*(Short.modulus N).natAbs

def axisCap (N t : ℕ) := phaseCap N t t*t

def planSize : Level.Plan → ℕ
  | .flat _ => 0
  | .box C _ _ => max (chartSize C) (chartSize (transposeZ C))

def maxChart (v : Indices) :=
  max (square planSize v.high) (max (square planSize v.mid) (square planSize v.low))

def offsetCap (N t : ℕ) := 3*t*1 + (snapCap N t + snapCap N t)

def tri (X B i : ℕ) :=
  Regular.total (fun j => 3*(3*(3*(3*X)^j*(3*X)^(i-j))*i.choose j)*B) (i+1)

def poleMax (n q X B r : ℕ) (e : Fin 2) :=
  3*(3*r)^(e.val+1)*Regular.total (fun i =>
    3*(Fields.signed (Fields.inverseCoeff n e i)).cap*tri X B i) q

def polyMax (n N m X B Z : ℕ) :=
  Regular.total (fun i => 3*(3*m*(16*Short.radius N)^i)*
    (3*(3*Z)^i*Regular.total (fun j => 3*i.choose j*tri X B j) (i+1))) n

def axisMax (n q N m Y B : ℕ) (w : Bool) :=
  let v := axisCap N Y
  let X := offsetCap N v
  let r := 3*((Center.size N (denominator N)*1)^1+1)*1
  let t := poleMax n q X (B+B) r (if w then 1 else 0)
  3*(3*Y*1)*(t + polyMax n N m X (B+B) (3*8*v))

def fieldCap (n q N m Y B : ℕ) (w : Bool) :=
  let t := axisMax n q N m Y B w
  t+t+t

def endpointCap (n q N m : ℕ) (A : PreparedZ) (w : Bool) :=
  let v := fieldCap n q N m (maxChart A.plans) (boxCap A.boxes) w
  v+v+v

def regularCap (n N m : ℕ) (T : RowTables) :=
  let x := 3*8*phaseCap N N.sqrt (tagCap N+tagCap N)
  let v := square id T.powers
  Regular.total (fun j => 3*(3*m*(16*Short.radius N)^j)*
    Regular.total (fun i =>
      let z := 3*(3*(3*x)^i*(3*x)^(j-i))*j.choose i
      3*z*(3*(N.sqrt+1)*v + 3*N.sqrt*v)) (j+1)) n

end Rectangles.Analysis.Digits.Fast.Online
