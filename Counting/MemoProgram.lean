import MemoWindow
import CachedCost
namespace Rectangles.Analysis.Digits.Memo
open Line Line.Fixed Line.ZTransform Spread Spread.TwoPass Poles Sparse
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

def term (t : Bank) (N : ℕ) (ord w : Bool) (d v : ℕ) (p : Pair) :=
  mul (mul (window N t p.1) (if w then num (p.1-p.2) else num 1))
    (if ord then second w p.1 (p.1+p.2) d v else first w p.1 (p.1+p.2) d v)

def make (t : Bank) (N m : ℕ) (a : List Pair) (ord : Bool) (s : Source) : Packet :=
  let v := (s.2 : ZMod s.1).val
  let H := MainFFT.bits N + (12*TwoPass.widthZ N+5*precision N+26)
  let c := fun w => reduced m a (term t N ord w s.1 v)
  let z := mul (packed (c false) (c true)) (Digits.phase s.1 (v*((s.1-1)*((N+1)/2))))
  ⟨↑(MainFFT.len N*v),s.1,z.eval H⟩

def row (t : Bank) (N m : ℕ) (ord : Bool) (d : ℕ) :=
  let a := support N.sqrt d
  (unitList d).map (fun u => make t N m a ord ⟨d,u⟩)

def input (N : ℕ) : Input :=
  let t := build N
  let m := (pairs (2*N.sqrt-1)).length
  let ds := (List.range (4*N.sqrt)).filter (fun d => 1 ≤ d)
  ⟨ds.flatMap (row t N m false),ds.flatMap (row t N m true),Cached.samples N⟩

def run (N : ℕ) : Array ℤ :=
  if 2 ≤ N then (TwoPass.execute N (input N)).counts.data else Array.replicate N 0

theorem termEq (N : ℕ) (ord w : Bool) (d v : ℕ) :
    term (build N) N ord w d v = Sparse.term N ord w d v := by
  funext p
  simp only [term,windowEq,Sparse.term,scalarCode]

theorem makeEq (N m : ℕ) (l : List Pair) (ord : Bool) :
    make (build N) N m l ord = Sparse.make N m l ord := by
  funext s
  simp only [make,termEq,Sparse.make]

theorem rowEq (N m : ℕ) (ord : Bool) :
    row (build N) N m ord = Sparse.row N m ord := by
  funext d
  simp only [row,makeEq,Sparse.row]

theorem inputEq (N : ℕ) : input N = Cached.input N := by
  simp only [input,rowEq,Cached.input]

theorem agrees (N : ℕ) : run N = Cached.run N := by
  simp only [run,inputEq,Cached.run,TwoPass.execute,Cached.parameters]

theorem correct (N : ℕ) :
    (run N).size = N ∧
    ∀ i < N, (run N).getD i 0 = ((Geometry.rectangles (i+1)).card : ℤ) := by
  rw [agrees]
  exact Cached.correct N

end Rectangles.Analysis.Digits.Memo
