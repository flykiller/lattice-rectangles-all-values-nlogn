import FastQueryCore
import FastOnlineInput
import FastOnlineReach
namespace Rectangles.Analysis.Digits.Fast.Online
open Line Line.Fixed Safe Far Level Transfer
open Nodal (orders)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {N s b k d j m i l r e a n q c : ℕ} {w p : Bool}

-- All precision selection and construction is confined to setup.
-- n and its cast are kept together so the executable uses the computed order.
structure Ready where
  N : ℕ
  n : ℕ
  q : ℕ
  castIdx : Fin n → Fin orders
  w : Bool
  p : Bool
  c : ℕ
  j : ℕ
  rowBits : ℕ
  leafBits : ℕ
  boxBits : ℕ
  a : ℕ
  tree : PreparedZ
  rows : RowTables
  rotations : Interp.Bank n
  points : Single.Bank
  regular : Regular.Bank
  fields : Fields.Bank

def install (n q N c j rowBits leafBits regBits boxBits : ℕ) (h : Fin n → Fin orders)
    (w p : Bool) (A : PreparedZ) (T : RowTables) (u : Fin n → VecZ) : Ready :=
  let m := Interp.mass n u
  let a := c+1+extra (rotateCap n h N T)
  let f := endpointCap n q N m A w
  ⟨N,n,q,h,w,p,c,j,rowBits,leafBits,boxBits,a,A,T,Interp.prepare n N a,
    Single.build N N.sqrt (Single.needed N (Single.bits N.sqrt c)),
    Regular.build n N (c+extra (regularCap n N m T)) regBits u,
    Fields.build n N (c+extra (f+f)) regBits u⟩

def query (S : Ready) (s l r : ℕ) : Series.Fraction :=
  let x := (sampleInterval S.N s S.q S.n S.p S.tree S.rows l r).data
  let y := Interp.runWith S.n S.castIdx S.N s S.a S.rowBits (S.c+1) S.p S.rotations x
  let z := Single.applyBoth S.N s S.N.sqrt S.c S.w S.p S.points y
  finishQuery S.n S.q S.N s S.j l r S.leafBits S.boxBits S.w S.p S.regular S.fields z

def assemble (m n q N b c : ℕ) (h : Fin n → Fin orders) (R : ReadZ)
    (w p : Bool) (cache : Cache) (u : Fin orders → VecZ) : Ready :=
  let v := Catalogue.width n q N
  let B := Catalogue.bank n q v N Direction.computed
  let j := coeffBits N + 2
  let L := Level.make N B (Level.build (Catalogue.makeLine Catalogue.columns) b j N w p R) cache
  let T : RowTables := ⟨CyclicRow.build N 1,CyclicRow.build N 2,
    makePowers N n,Center.init N (denominator N) (c+1)⟩
  install n q N c j (Catalogue.rowWidth n N) (Catalogue.leafWidth m n N)
    (Catalogue.sampleWidth n N) v h w p L T (u ∘ h)

def prepareAt (N b c : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache)
    (u : Fin orders → VecZ) : Ready :=
  let m := Catalogue.bitsQ Catalogue.columns
  assemble m (Nodal.stepsFor m+1) (6*(Nodal.stepsFor m+1)) N b (c+7) Catalogue.orderIndex R w p cache u

def prepare (N b : ℕ) (R : ReadZ) (w p : Bool) (cache : Cache) (u : Fin orders → VecZ) : Ready :=
  prepareAt N b (coeffBits N) R w p cache u

theorem errorUnit (c : ℕ) (h : n ≤ m) :
    (n:ℝ)*stepSize (c+extra m) ≤ stepSize c/4 :=
  (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (small _)).trans (extraStep _ _)
