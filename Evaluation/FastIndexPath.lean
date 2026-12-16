import FastChartCore

namespace Rectangles.Analysis.Line.Nodal
def window (l r : ℕ) (g : ℕ → ℕ) :=
  if r ≤ l then Tips.empty else if r = l+1 then Tips.one (g l)
  else Tips.many (g l) (g (l+1)) (g (r-1))

abbrev Span := ℤ × ℤ

structure Path where
  x : ℤ
  y : ℤ
  dx : ℤ
  dy : ℤ
  last : ℕ

def coord (p : Path) (i : ℤ) := p.x+p.dx*i
def heightAt (p : Path) (i : ℤ) := p.y+p.dy*i

def walk (I : Span) (d : ℤ) (i : ℕ) := if d < 0 then I.2-i else I.1+i
def lengthI (I : Span) := (I.2-I.1+1).toNat
def pathTips (p : Path) (I : Span) :=
  let g := fun k => (coord p (walk I p.dx k)).toNat
  if I.2 < I.1 then Tips.empty else if p.dx = 0 then Tips.one p.x.toNat
  else window 0 (lengthI I) g

def along (C : ChartZ) : Path :=
  if C.s.A = 0 then ⟨C.o.1,C.o.2,C.s.b,C.k,C.s.B⟩
  else ⟨C.o.1,C.o.2,C.s.a,C.j,C.s.A⟩

end Rectangles.Analysis.Line.Nodal

namespace Rectangles.Analysis.Digits.Fast.Strip
open Line Line.Fixed Line.Nodal
-- Intersect with a+b*i<0. Both endpoints are inclusive integers.
def cut (I : Span) (a b : ℤ) : Span :=
  if 0 < b then (I.1,min I.2 (-(a/b)-1))
  else if b < 0 then (max I.1 (a/(-b)+1),I.2)
  else if a < 0 then I else (1,0)

def limits (p : Path) (l r : ℕ) (a D : ℤ) (m R : ℕ) : Span :=
  let I := cut (0,p.last) (l-p.x) (-p.dx)
  let J := cut I (p.x-r-1) p.dx
  let c := 2*(m:ℤ)*(a*p.x-D*p.y)
  let b := 2*(m:ℤ)*(a*p.dx-D*p.dy)
  let h := (R:ℤ)*D
  cut (cut J (c-h) b) (-c-h) (-b)

def clipped (N s m l r : ℕ) (p : Path) :=
  limits p l r (slopeNum N s m) (scale N m) m (Short.radius N)

-- Constant-size description of a long line, including a vertical one.
def tips (N s m l r : ℕ) (c : ChartZ) :=
  let p := along c
  pathTips p (clipped N s m l r p)

end Rectangles.Analysis.Digits.Fast.Strip
