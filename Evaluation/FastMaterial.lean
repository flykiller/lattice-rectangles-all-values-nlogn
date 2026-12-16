import FastTensorGroup
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue Machine.Mixed
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

-- Materialize the whole vector before returning. In particular no request
-- for a coordinate is an argument of sweep or of the FFT in strand.
def tab {n : ℕ} {α : Type} (f : Fin n → α) : Vector α n := Vector.ofFn f

theorem tabGet {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) : (tab f).get i = f i := by
  simp [tab,Vector.get,Vector.ofFn]
  rfl

@[noinline] def strand (n : ℕ) (back : Bool) (H A : ℕ) (f : Fin n → VecZ) : Vector VecZ n :=
  if n = 1 then tab f else if n = 2 then tab (binaryStep f) else
    let x := execute n A H (fun i => liftZ H A (extend f i))
    tab fun k => load x.data (frequency back k)

def sweep (back : Bool) (H : ℕ) : (s : Shape) → ℕ → (Ix s → VecZ) → Vector VecZ s.size
  | .one,_,f => tab f
  | .axis n,A,f => strand n back H A f
  | .both a b,A,f =>
    let rows := tab fun i : Ix a => sweep back H b A (fun j => f (join (i,j)))
    let cols := tab fun j : Ix b => sweep back H a (grow b A) (fun i => (rows.get i).get j)
    tab fun k => let p := (join (a:=a) (b:=b)).symm k; (cols.get p.2).get p.1

theorem sweepEq (back : Bool) (H : ℕ) (s : Shape) (A : ℕ) (f : Ix s → VecZ) (i : Ix s) :
    (sweep back H s A f).get i = pass back H s A f i := by
  induction s generalizing A with
  | one => simp only [sweep,tabGet,pass]
  | axis n =>
    change Fin n → VecZ at f
    change Fin n at i
    change (strand n back H A f).get i = axisPass n back H A f i
    unfold strand axisPass
    split_ifs <;> exact tabGet _ _
  | both a b ia ib => simp only [sweep,tabGet,ia,ib,pass,rememberEq]

@[noinline] def material (s : Shape) (A B b : ℕ) (a c : Ix s → Code) : Array VecZ :=
  let g := extra (guard s A B)
  let H := b+g
  let x := tab (fun i => (a i).eval H)
  let y := tab (fun i => (c i).eval H)
  let v := sweep false H s (A+1) x.get
  let w := sweep false H s (B+1) y.get
  let L := grow s (A+1)*grow s (B+1)+1
  let p := tab fun i => cross H (v.get i) (w.get i)
  let z := sweep true H s L p.get
  Array.ofFn fun i => finish s.size H (grow s L) g (z.get i)

theorem tabFn {n : ℕ} {α : Type} (f : Fin n → α) : (tab f).get = f :=
  funext (tabGet f)

theorem materialEq (s : Shape) (A B b : ℕ) (a c : Ix s → Code) :
    material s A B b a c = Array.ofFn (executeAll s A B b a c) := by
  simp only [material,tabFn,sweepEq,executeAll,initial,rememberEq]

@[noinline] def groupArray {e : ℕ} (r : Radices (U e)) (t : Tables e) (A B b : ℕ)
    (a c : U e → Code) : Array VecZ :=
  material r.shape A B b (fun i => a (read t i.val)) (fun i => c (read t i.val))

theorem groupArrayEq {e : ℕ} (r : Radices (U e)) (t : Tables e) (A B b : ℕ)
    (a c : U e → Code) (u : U e) :
    load (groupArray r t A B b a c) (index t u) = through r t A B b a c u := by
  rw [groupArray,materialEq]; rfl

end Rectangles.Analysis.Digits.Fast.Tensor
