import FastFieldJoint
namespace Rectangles.Analysis.Digits.Fast.Fields
open Line Line.Fixed Safe Far Level Finset
open Nodal (orders)
open Interp (Ball)
open Series (Fraction asC)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k : ℕ} {w p : Bool}

open Regular (natZ natValid sumZ sumValid powerZ powerValid)
open Regular (total sumCap powerCap)
-- Natural-number pass for precision selection, with no phase or root evaluation.
def triangleLimit (x y i : ℕ) (read : ℕ → VecZ) :=
  Regular.total (fun j => 3*(3*(3*(3*x)^j*(3*y)^(i-j))*i.choose j)*
    (Series.vector (read j)).bound) (i+1)

theorem triangleCap (b i : ℕ) (read : ℕ → VecZ) (u v : Ball) :
    (triangleZ b u v i read).cap = triangleLimit u.cap v.cap i read := by
  apply sumCap
  intro j _
  simp only [Interp.Ball.product,powerCap,natZ,Interp.rational,Interp.exactZ]

def polesLimit (n q : ℕ) (v : Array AxisData) (l : Fin 3) (x y r : ℕ) (e : Fin 2) :=
  3*(3*r)^(e.val+1)*Regular.total (fun i =>
    3*(signed (inverseCoeff n e i)).cap*
      triangleLimit x y i (poleAt v l.val e.val i)) q

theorem polesCap (n q b : ℕ) (v : Array AxisData) (l : Fin 3) (f : Frame) (e : Fin 2) :
    (poles n q b v l f e).cap = polesLimit n q v l f.x.cap f.y.cap f.inv.cap e := by
  simp only [poles,polesLimit,Interp.Ball.product,powerCap]
  congr 1
  apply sumCap
  intro j _
  simp only [triangleCap]

def planeLimit (v : Array AxisData) (l : Fin 3) (x y i : ℕ) :=
  Regular.total (fun j => 3*i.choose j*triangleLimit x y j (regularAt v l.val i j)) (i+1)

theorem planeCap (b : ℕ) (v : Array AxisData) (l : Fin 3) (x y : Ball) (i : ℕ) :
    (plane b v l x y i).cap = planeLimit v l x.cap y.cap i := by
  apply sumCap
  intro j _
  simp only [Interp.Ball.product,triangleCap,natZ,Interp.rational]

def regularLimit (n N m : ℕ) (v : Array AxisData) (l : Fin 3) (x y z : ℕ) :=
  Regular.total (fun i => 3*(3*m*(16*Short.radius N)^i)*
    (3*(3*z)^i*planeLimit v l x y i)) n

theorem regularCap (n N a b h : ℕ) (v : Array AxisData) (l : Fin 3) (f : Frame) (u : Fin n → VecZ) :
    (regular n b v l f (build n N a h u)).cap =
      regularLimit n N (Interp.mass n u) v l f.x.cap f.y.cap f.z.cap := by
  apply sumCap
  intro i hi
  simp only [Interp.Ball.product,planeCap,powerCap,build,Regular.build,tabGet _ _ hi]
  rfl

def boxLimit (n q N s m : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData) :=
  let d := denominator N
  let u := Box.axisA N s d C
  let x := (offset N (Box.axis N s d C.o.1 C.o.2 1) u).cap
  let y := (offset N (Box.axis N s d C.s.b C.k C.s.B) u).cap
  let z := 3*8*(vec u).cap
  let r := 3*((Center.size N d*1)^1+1)*1
  let g := fun l =>
    let t := if w then polesLimit n q v l x y r 1 else polesLimit n q v l x y r 0
    3*(weights N C p l).cap*(t + regularLimit n N m v l x y z)
  g 0+g 1+g 2

theorem boxCap (n q N s a b h : ℕ) (w p : Bool) (C : ChartZ) (v : Array AxisData)
    (u : Fin n → VecZ) :
    (box n q N s b w p C v (build n N a h u)).cap =
      boxLimit n q N s (Interp.mass n u) w p C v := by
  cases w <;> simp only [box,axis,Interp.Ball.plus,Interp.Ball.product,Interp.Ball.neg,
    Bool.false_eq_true,ite_false,ite_true,polesCap,regularCap] <;> rfl

end Rectangles.Analysis.Digits.Fast.Fields
