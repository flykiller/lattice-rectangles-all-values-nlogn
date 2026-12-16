import FastReaderCore

namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Build
def search (f : VecZ → Bool) (t : Array VecZ) : ℕ → ℕ → ℕ → ℕ
  | 0,i,_ => i
  | n+1,i,j =>
    if i < j then
      let k := (i+j)/2
      if f (t.getD k (0,0)) then search f t n (k+1) j else search f t n i k
    else i

def rank (f : VecZ → Bool) (t : Array VecZ) :=
  search f t (Nat.clog 2 (t.size+1)) 0 t.size

def normPair (x y : ℤ) : VecZ :=
  if y = 0 then (0,1) else if y < 0 then (-x,-y) else (x,y)

def leSlope (a b : ℤ) (p : VecZ) : Bool :=
  let u := normPair p.2 p.1
  let v := normPair b a
  decide (u.1*v.2 ≤ v.1*u.2)

def code (A : ℕ) (a b : ℤ) (t : Array VecZ) : OrderCode :=
  let n := rank (leSlope a b) t
  let d : VecZ := (1,-(A:ℤ)-1)
  let q := if a = 0 then (1,(A:ℤ)+1) else if n = 0 then d else t.getD (n-1) d
  (q,decide (a < 0 ∨ (a = 0 ∧ b < 0)))

def bounds (s : SliceZ) (c : OrderCode) (points : Array VecZ) : Nodal.Address :=
  let find := fun e => rank (fun i => decide (s.a*i.1+s.b*i.2 ≤ e)) points
  ⟨c,find s.l,find s.r⟩

def fetch (A : ℕ) (t : Rows) (c : OrderCode) :=
  let v := t.getD (c.1.1-1).toNat #[]
  let pair := v.getD (c.1.2+((A+1:ℕ):ℤ)).toNat (empty,empty)
  if c.2 then pair.2 else pair.1

def plane {α : Type} (N : ℕ) (t : Plane α) (a : α) (k : VecZ) :=
  let f := 2^(Nat.clog 2 (N+2)/60)
  let w := 4096*4096+1
  let row := t.getD (k.1+((4096*32+1)*Short.radius N^2*f:ℕ)).toNat #[]
  row.getD (k.2+(w*(Nat.clog 2 (N+2)+1)*f:ℕ)).toNat a

def getKeys (N : ℕ) (t : Family Rows) (k : Key) :=
  plane N (plane N t #[] k.1) #[] k.2

def page (t : Store) (z : Shape) : PageZ :=
  (t.getD z.1 #[]).getD z.2 ⟨#[],#[]⟩

def locate (N : ℕ) (t : Store) (s : SliceZ) (z : Shape) (k : Key) :
    Nodal.Address × Block :=
  let p := page t z
  let c := Box.code s.A s.a s.b p.directions
  let a := fetch s.A (getKeys N p.pages k) c
  (bounds s c a.order,a)

end Rectangles.Analysis.Digits.Fast.Box
