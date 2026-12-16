import FastSeriesQuery
import FastRegQuery
import FastSeriesCenter
namespace Rectangles.Analysis.Digits.Fast.Series
open Line Line.Fixed Safe Far
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N m d j n : ℕ}


open Line.ZTransform

def run (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d b : ℕ) (T : Tables) :
    Counted Packet :=
  let q := request N x m r
  let u := pair T q.left
  let v := pair T q.right
  let t := (centerCode N x m r p d q.atTerm).eval b
  ⟨⟨q,u.data,t,v.data⟩,u.reads+v.reads⟩

theorem readCount (N : ℕ) (x : ℤ) (m : ℕ) (r : Row) (p : Bool) (d b : ℕ) (T : Tables) :
    (run N x m r p d b T).reads = 16 := by
  simp only [run,pair,query,get]

noncomputable def value (N d b : ℕ) (β c e : ℂ) (a : Packet) :=
  let z := val a.key.offset
  let w := c+e*a.key.atTerm
  ((-β)^d)⁻¹ * interpret N (-z) w (-e) a.left + unpack b a.term +
    (β^d)⁻¹ * interpret N z w e a.right


theorem pairEq (T : Tables) (a : Address) : (pair T a).data = readTail T a := by
  simp only [pair,query,get,readTail,fetch]

theorem diff (N d b n : ℕ) (a β c e : ℂ) (q : Request) (v : VecZ)
    (hk : q.atTerm = Line.pick a β n) (hz : val q.offset = Line.shift a β q.atTerm)
    (hl : interpret N (-val q.offset) (c+e*q.atTerm) (-e) (readTail (model N d) q.left) =
      Nodal.lengthSum N d (-val q.offset) (c+e*q.atTerm) (-e) q.atTerm)
    (hr : interpret N (val q.offset) (c+e*q.atTerm) e (readTail (model N d) q.right) =
      Nodal.lengthSum N d (val q.offset) (c+e*q.atTerm) e (n-q.atTerm)) :
    value N d b β c e ⟨q,readTail (model N d) q.left,v,readTail (model N d) q.right⟩ -
      Nodal.arrayLine N d a β c e n =
    unpack b v - Line.atIndex a β c e d q.atTerm := by
  simp only [value,Nodal.arrayLine,← hk,← hz,hl,hr,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub]

theorem resultError (hN : 2 ≤ N) (x : ℤ) (hm : 0 < m) {r : Row}
    (h : Nodal.good N ((x:ℝ)/m) r) (p : Bool) (hd : d ≤ 2) (b : ℕ) :
    let a := Nodal.α N ((x:ℝ)/m) r
    let β := Nodal.β N ((x:ℝ)/m) r
    let c := wt N p r.start
    let e := Line.slope N p r
    let out := run N x m r p d b (model N d)
    ‖value N d b β c e out.data - Nodal.lineRead (growthR N) a β c e d r.last‖ ≤ stepSize b := by
  intro a β c e out
  let q := request N x m r
  have hk : q.atTerm = Line.pick a β r.last := (requestEq N x hm r h.2.1).1
  have hz : val q.offset = Line.shift a β q.atTerm := (requestEq N x hm r h.2.1).2.1
  have ht := tailsEq N d x hm r h.2.1 (c+e*q.atTerm) e
  have he := diff N d b r.last a β c e q ((centerCode N x m r p d q.atTerm).eval b)
    hk hz ht.1 ht.2
  rw [Nodal.arrayLineEq hN h hd c e] at he
  simp only [out,run,pairEq]
  rw [he]
  exact (centerGood hN x hm r h.1 p d q.atTerm).accurate b

end Rectangles.Analysis.Digits.Fast.Series
