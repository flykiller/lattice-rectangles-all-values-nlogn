import FastRegQuery

/- Integer operations on endpoint packets. These are the evaluator definitions
   used by the analytic and machine proofs alike. -/
namespace Rectangles.Analysis
open Line Line.Fixed

namespace Line
inductive Tips where
  | empty
  | one (a : ℕ)
  | many (a b c : ℕ)

abbrev LeafKey := VecZ × VecZ

structure SliceZ where
  A : ℕ
  B : ℕ
  a : ℤ
  b : ℤ
  l : ℤ
  r : ℤ
  ordered : l ≤ r

structure ChartZ where
  s : SliceZ
  o : VecZ
  j : ℤ
  k : ℤ

end Line

namespace Line.Fixed
def nearest (x y : ℤ) := (2*x+y)/(2*y)

end Line.Fixed

namespace Digits.Fast.Short
def width (N : ℕ) : ℕ := 2^(2*Nat.clog 2 N.sqrt/5)

def horizontal (N : ℕ) (x : ℤ) (m r : ℕ) :=
  nearest ((x-nearest x m*m)*r*16384*(radius N:ℤ)^3) m

def vertical (N r : ℕ) :=
  nearest ((2*(Nat.clog 2 (N+2):ℤ)+69)*r*16384*(radius N:ℤ)^3) (9*modulus N)

def key (N : ℕ) (x : ℤ) (m l : ℕ) : LeafKey :=
  ((horizontal N (x*l) m 1,vertical N l),
   (horizontal N x m (width N),vertical N (width N)))

end Digits.Fast.Short

namespace Digits.Fast.Series
def ratioZ (u v : VecZ) : Fraction :=
  ⟨u.1*v.1+u.2*v.2,u.2*v.1-u.1*v.2,v.1^2+v.2^2⟩

end Digits.Fast.Series

namespace Digits.Fast.Interp.Ball
def neg (u : Ball) : Ball := ⟨Series.opposite u.out,u.cap⟩

end Digits.Fast.Interp.Ball

namespace Digits.Fast.Interp
def recipZ (v : VecZ) : Ball := ⟨Series.ratioZ (1,0) v,1⟩

end Digits.Fast.Interp

namespace Digits.Fast.Box
def axis (N : ℕ) (x : ℤ) (m : ℕ) (b u : ℤ) (w : ℕ) : VecZ :=
  (-b*(2*(Nat.clog 2 (N+2):ℤ)+69)*m*w, (x*b-u*m)*9*Short.modulus N*w)

def axisA (N : ℕ) (x : ℤ) (m : ℕ) (C : ChartZ) := axis N x m C.s.a C.j C.s.A

def bits (N : ℕ) :=
  let p := Nat.clog 2 (N+2)
  12 + 2*((p+9)/10) + p/60

def snap (N : ℕ) (u v : VecZ) : VecZ :=
  let z := Series.ratioZ u v
  if z.den = 0 then (0,0) else
    (nearest (z.re*2^bits N) z.den,nearest (z.im*2^bits N) z.den)

end Digits.Fast.Box

namespace Digits.Fast.Level
def width (N i : ℕ) := 2^(i*Nat.clog 2 N.sqrt/5)

def floorBlock (d e : ℕ) := (e-1)/d*d

abbrev Columns := VecZ × VecZ

structure Slice where
  tips : Tips
  values : Array (Array Columns)

def item (v : Slice) (d j : ℕ) := (v.values.getD d #[]).getD j 0

abbrev Triangle := Array (Array VecZ)

abbrev Pyramid := Array Triangle

def triangleGet (v : Triangle) (i j : ℕ) := (v.getD i #[]).getD j 0

def pyramidGet (v : Pyramid) (i j r : ℕ) := triangleGet (v.getD i #[]) j r

structure AxisData where
  poles : Array Triangle
  regular : Pyramid

def blankAxis : AxisData := ⟨#[],#[]⟩

def poleAt (t : Array AxisData) (a e i j : ℕ) :=
  triangleGet ((t.getD a blankAxis).poles.getD e #[]) i j

def regularAt (t : Array AxisData) (a i j r : ℕ) :=
  pyramidGet (t.getD a blankAxis).regular i j r

inductive NearPacket where
  | flat (v : Tips)
  | box (c : ChartZ) (v : Array AxisData) (t : Tips)

structure SmallPart where
  value : VecZ
  near : NearPacket

structure Bundle where
  high : Option SmallPart
  mid : Option SmallPart
  low : Option SmallPart
  tail : Slice

end Digits.Fast.Level

namespace Digits.Fast.Single
open Level
open Series (Fraction)
open Interp (Ball)
abbrev Output := Option (Bundle × Done × Done × Done × Done)

end Digits.Fast.Single

namespace Digits.Fast.Parts
open Level
open Series (Fraction)
open Interp (Ball)
def minus (x y : Fraction) := plus x (Series.opposite y)

def integer (z : ℤ) : Fraction := ⟨z,0,1⟩

def dyadic (b : ℕ) (v : VecZ) := Transfer.ratio b 1 v

def powerQ (z : Fraction) : ℕ → Fraction
  | 0 => integer 1
  | i+1 => timesQ (powerQ z i) z

def sumQ (f : ℕ → Fraction) : ℕ → Fraction
  | 0 => integer 0
  | i+1 => plus (sumQ f i) (f i)

def rate (N s : ℕ) : Fraction :=
  ⟨9*s,2*(Nat.clog 2 (N+2):ℤ)+69,9*(denominator N:ℤ)⟩

def axisA (N s l : ℕ) :=
  minus (timesQ (rate N s) (integer l)) (integer (nearest ((s:ℤ)*l) (denominator N)))

def axisB (N s : ℕ) :=
  timesQ (minus (rate N s) (integer (nearest s (denominator N)))) (integer (Short.width N))

def localZ (N : ℕ) (x : Fraction) (v : VecZ) :=
  minus (timesQ x (integer (8192*(Short.radius N:ℤ)^3))) (dyadic 1 v)

def coords (N s l : ℕ) :=
  let v := Short.key N s (denominator N) l
  (localZ N (axisA N s l) v.1,localZ N (axisB N s) v.2)

def decodeZ (N l b : ℕ) (p : Bool) (z : VecZ × VecZ) :=
  let x := (Interp.weight N p l).out
  let y := if p then (Interp.rational 1 N.sqrt).out else integer 0
  plus (timesQ x (dyadic b z.1)) (timesQ y (dyadic b z.2))

def blendZ (x y : Fraction) (d j : ℕ) :=
  timesQ (timesQ (powerQ x j) (powerQ y (d-j))) (integer (d.choose j))

def leaf (n N s e b : ℕ) (p : Bool) (v : Slice) :=
  let l := floorBlock (width N 2) e
  let z := coords N s l
  sumQ (fun d => sumQ (fun j => timesQ (blendZ z.1 z.2 d j)
    (decodeZ N l b p (item v d j))) (d+1)) n

def far (N k : ℕ) : Option SmallPart → Fraction
  | none => integer 0
  | some z => Transfer.ratio k ((denominator N)^94) z.value

def boxes : Option SmallPart → Option NearPacket
  | none => none
  | some z => some z.near

structure Side where
  value : Fraction
  high : Option NearPacket
  mid : Option NearPacket
  low : Option NearPacket

def side (n N s k e b : ℕ) (w p : Bool) (T : Regular.Bank) : Single.Output → Side
  | none => ⟨integer 0,none,none,none⟩
  | some (r,x,y,z,t) =>
    let f := Regular.row n N s w p T
    let g := fun a j => plus (far N k a) (f j)
    let o := plus (plus (g r.high x) (g r.mid y)) (g r.low z)
    ⟨plus o (plus (leaf n N s e b p r.tail) (f t)),boxes r.high,boxes r.mid,boxes r.low⟩

def runWith (n N s k l r b : ℕ) (w p : Bool) (T : Regular.Bank)
    (v : Single.Output × Single.Output) :=
  (side n N s k r b w p T v.1,side n N s k (l-1) b w p T v.2)

end Digits.Fast.Parts

namespace Digits.Fast.Fields
open Level
open Series (Fraction)
open Interp (Ball)
open Regular (natZ powerZ sumZ)
def alt (n i : ℕ) : ℤ := if i < 6*n then (-1)^i else 0

def inverseCoeff (n : ℕ) (e : Fin 2) (i : ℕ) : ℤ :=
  alt n i * (if e.val = 0 then 1 else (i:ℤ)+1)

def vec (u : VecZ) := Interp.exactZ 0 u

def signed (i : ℤ) := vec (i,0)

def offset (N : ℕ) (u v : VecZ) : Ball :=
  ((vec u).product (Interp.recipZ v)).plus (Interp.exactZ (Box.bits N) (Box.snap N u v)).neg

def weights (N : ℕ) (C : ChartZ) (p : Bool) (j : Fin 3) : Ball :=
  if p then
    let x := if j.val = 0 then C.o.1 else if j.val = 1 then (C.s.a:ℤ) else C.s.b
    (signed x).product (Interp.rational 1 N.sqrt)
  else natZ (if j.val = 0 then 1 else 0)

structure Bank where
  poly : Regular.Bank
  invScale : Ball

structure Frame where
  x : Ball
  y : Ball
  z : Ball
  inv : Ball

def frame (N s : ℕ) (T : Bank) (C : ChartZ) : Frame :=
  let m := denominator N
  let v := Box.axisA N s m C
  ⟨offset N (Box.axis N s m C.o.1 C.o.2 1) v,
    offset N (Box.axis N s m C.s.b C.k C.s.B) v,
    (Interp.Ball.product ⟨T.poly.scale,8⟩ (vec v)),T.invScale.product (Interp.recipZ v)⟩

def triangleZ (b : ℕ) (u v : Ball) (i : ℕ) (read : ℕ → VecZ) :=
  sumZ (fun j =>
    let z := ((powerZ u j).product (powerZ v (i-j))).product (natZ (i.choose j))
    z.product (Interp.exactZ b (read j))) (i+1)

def poles (n q b : ℕ) (v : Array AxisData) (l : Fin 3) (f : Frame) (e : Fin 2) :=
  (powerZ f.inv (e.val+1)).product (sumZ (fun i =>
    (signed (inverseCoeff n e i)).product
      (triangleZ b f.x f.y i (poleAt v l.val e.val i))) q)

def plane (b : ℕ) (v : Array AxisData) (l : Fin 3) (x y : Ball) (i : ℕ) :=
  sumZ (fun j => (natZ (i.choose j)).product
    (triangleZ b x y j (regularAt v l.val i j))) (i+1)

def regular (n b : ℕ) (v : Array AxisData) (l : Fin 3) (f : Frame) (T : Bank) :=
  sumZ (fun i => (T.poly.data.getD i (natZ 0)).product
    ((powerZ f.z i).product (plane b v l f.x f.y i))) n

def axis (n q N b : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData)
    (l : Fin 3) (f : Frame) (T : Bank) : Ball :=
  let pole := if w then poles n q b v l f 1 else (poles n q b v l f 0).neg
  (weights N C p l).product (pole.plus (regular n b v l f T))

def box (n q N s b : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData) (T : Bank) :=
  let f := frame N s T C
  let g := fun l => axis n q N b w p C v l f T
  ((g 0).plus (g 1)).plus (g 2)

def contribution (n q N s b : ℕ) (w p : Bool) (T : Bank) : Option NearPacket → Ball
  | some (.box C v _) => box n q N s b w p C v T
  | _ => natZ 0

def remainder (n q N s b : ℕ) (w p : Bool) (T : Bank) (z : Parts.Side) :=
  let f := contribution n q N s b w p T
  ((f z.high).plus (f z.mid)).plus (f z.low)

def finish (n q N s b : ℕ) (w p : Bool) (T : Bank) (z : Parts.Side) :=
  Parts.plus z.value (remainder n q N s b w p T z).out

def runWith (n q N s b : ℕ) (w p : Bool) (T : Bank) (v : Parts.Side × Parts.Side) :=
  let f := finish n q N s b w p T
  Parts.minus (f v.1) (f v.2)

end Digits.Fast.Fields
end Rectangles.Analysis
