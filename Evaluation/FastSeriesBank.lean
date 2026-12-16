import FastSeriesQuery
import FastSeriesAddress
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}

open Finset

def readTail (T : Tables) (a : Address) : Tail :=
  ⟨fetch T.plain a,fetch T.weighted a⟩

noncomputable def model (N d : ℕ) : Tables :=
  ⟨Nodal.cube N d false,Nodal.cube N d true⟩

noncomputable def evalAt (N : ℕ) (z : ℂ) (v : Words.Vector) :=
  let u := Nodal.nodes (Line.scale z) (growthR N) (center (Line.scale z) (growthR N) z)
  (Lagrange.interpolate univ u (fun s => unpack (Words.rowBits N) (v s))).eval z

noncomputable def interpret (N : ℕ) (z c e : ℂ) (v : Tail) :=
  c*evalAt N z v.plain + e*evalAt N z v.weighted

theorem readTailEq {f : Fraction} (h : 0 < f.den) (N d k : ℕ) (c e : ℂ) :
    interpret N (val f) c e (readTail (model N d) (locate N f k)) =
      Nodal.lengthSum N d (val f) c e k := by
  simp only [locateEq h,interpret,evalAt,readTail,model,fetch,Nodal.lengthSum,Nodal.get]

theorem requestEq (N : ℕ) (x : ℤ) (hm : 0 < m) (r : Row) (hs : 0 < r.step) :
    let a := Nodal.α N ((x:ℝ)/m) r
    let b := Nodal.β N ((x:ℝ)/m) r
    let q := request N x m r
    q.atTerm = Line.pick a b r.last ∧ val q.offset = Line.shift a b q.atTerm ∧
      0 < q.offset.den := by
  intro a b q
  have hp := positive N x hm r hs
  refine ⟨?_,?_,hp⟩
  · simp only [q,request,closestEq hp,ratioEq N x hm,Line.pick,a,b]
  · simp only [q,request,moveEq hp,ratioEq N x hm,Line.shift,a,b]

theorem tailsEq (N d : ℕ) (x : ℤ) (hm : 0 < m) (r : Row) (hs : 0 < r.step)
    (c e : ℂ) :
    let q := request N x m r
    let T := model N d
    let z := val q.offset
    interpret N (-z) c (-e) (readTail T q.left) = Nodal.lengthSum N d (-z) c (-e) q.atTerm ∧
    interpret N z c e (readTail T q.right) = Nodal.lengthSum N d z c e (r.last-q.atTerm) := by
  intro q T z
  have hp : 0 < q.offset.den := (requestEq N x hm r hs).2.2
  constructor
  · have hh := readTailEq (f:=opposite q.offset) hp N d q.atTerm c (-e)
    rw [oppositeEq] at hh
    exact hh
  · exact readTailEq hp N d (r.last-q.atTerm) c e

end Rectangles.Analysis.Digits.Fast.Series
