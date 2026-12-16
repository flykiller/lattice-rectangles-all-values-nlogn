import FastFieldLeaf
import FastFieldAxes

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open Regular (natZ)
open TransferWidth (Fr Scalar)
open Series (Fraction)
variable {L J D n q b k a c e N s : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}
  {z : VecZ} {r : Row} {w p : Bool} {T : Fields.Bank}

def DoneData (L D n N : ℕ) : Single.Done → Prop
  | .scalar x => Fr L x
  | .row r m t => Online.GoodRow N r ∧ m = (takePowers (makePowers N n) r.last n).data ∧
      Fr D t.1 ∧ Fr D t.2

structure RowSource (L J D n N s a c : ℕ) (z : VecZ) (v : Fin n → VecZ)
    (u : Vector VecZ n) : Prop where
  pos : 0 < N
  grid : s < grid N
  room : 16 ≤ J
  prec : precision N + 1 ≤ J
  table : Tables J n a c z v u
  width : rowWidth n J D ≤ L

def doneCost (n : ℕ) := outer n + 5

def doneAudit (h : RowSource L J D n N s a c z v u) (w p : Bool)
    (x : Single.Done) (hx : DoneData L D n N x) :
    Audit L (doneCost n) ⟨Regular.row n N s w p (bank n N a c z v u) x,0⟩ := by
  cases x with
  | scalar f => exact (Audit.liftQ (x:=f) hx).up (Nat.zero_le _)
  | row r m t =>
    rw [DoneData] at hx
    obtain ⟨hr,hm,ht⟩ := hx
    subst m
    have hg := eligible h.pos h.grid hr h.room h.prec
    let y := rowReplay n N s w p (bank n N a c z v u) r
      (takePowers (makePowers N n) r.last n).data t
    have hh := rowCost hg h.table w p r.last ht
    have hw : rowWidth n J D ≤ Expr.width L (doneCost n) :=
      h.width.trans (Nat.le_add_right _ _)
    refine ⟨y.2,⟨?_,Nat.zero_le _⟩,hh.2.2.1.trans ?_,hh.2.2.2.up hw⟩
    · exact (hh.1 ▸ hh.2.1 : Fr (rowWidth n J D)
        (Regular.row n N s w p (bank n N a c z v u)
          (.row r (takePowers (makePowers N n) r.last n).data t))).up hw
    · unfold doneCost rowProducts
      omega

def SideData (L D n N s k e b : ℕ) : Single.Output → Prop
  | none => True
  | some (r,x,y,z,t) =>
    Fr L (Parts.far N k r.high) ∧ Fr L (Parts.far N k r.mid) ∧ Fr L (Parts.far N k r.low) ∧
    LeafData L n N s e b r.tail ∧ DoneData L D n N x ∧ DoneData L D n N y ∧
    DoneData L D n N z ∧ DoneData L D n N t

def sideCost (n : ℕ) := 4 * doneCost n + leafCost n + 7

def sideAudit (h : RowSource L J D n N s a c z v u) (w p : Bool)
    (x : Single.Output) (hx : SideData L D n N s k e b x) :
    Audit L (sideCost n) ⟨(Parts.side n N s k e b w p (bank n N a c z v u) x).value,0⟩ := by
  match x with
  | none =>
    exact (Audit.liftQ (x:=Parts.integer 0) (fitsNat (Nat.zero_le (2^L))).frac).up (Nat.zero_le _)
  | some (r,f,g,m,t) =>
    rw [SideData] at hx
    obtain ⟨hf,hg,hm,ht,h1,h2,h3,h4⟩ := hx
    let A := (Audit.liftQ hf).plusQ (doneAudit h w p f h1)
    let B := (Audit.liftQ hg).plusQ (doneAudit h w p g h2)
    let C := (Audit.liftQ hm).plusQ (doneAudit h w p m h3)
    let E := (leafAudit ht p).plusQ (doneAudit h w p t h4)
    exact (((A.plusQ B).plusQ C).plusQ E).up (by unfold sideCost; omega)

def NearData (L n q N s b : ℕ) (p : Bool) (T : Fields.Bank) : Option NearPacket → Prop
  | some (.box C f _) => FieldData L n q b f (Fields.frame N s T C) T ∧
      ∀ i, Fits (L+1) (Fields.weights N C p i)
  | _ => True

def nearAudit (w : Bool) (x : Option NearPacket) (hx : NearData L n q N s b p T x) :
    Audit (L+1) (boxCost n q) (Fields.contribution n q N s b w p T x) := by
  match x with
  | some (.box C f _) =>
    rw [NearData] at hx
    exact boxAudit hx.1 hx.2 w
  | some (.flat _) | none =>
    exact (Audit.input (fitsNat (Nat.zero_le (2^(L+1))))).up (Nat.zero_le _)

def Remaining (L n q N s b : ℕ) (p : Bool) (T : Fields.Bank) (x : Parts.Side) :=
  NearData L n q N s b p T x.high ∧ NearData L n q N s b p T x.mid ∧
    NearData L n q N s b p T x.low

def finishCost (n q : ℕ) := sideCost n + 3*boxCost n q + 3

def finishAudit (w : Bool) (x : Parts.Side) (hx : Remaining L n q N s b p T x)
    (g : Audit (L+1) (sideCost n) ⟨x.value,0⟩) :
    Audit (L+1) (finishCost n q) ⟨Fields.finish n q N s b w p T x,0⟩ := by
  let A := nearAudit w x.high hx.1
  let B := nearAudit w x.mid hx.2.1
  let C := nearAudit w x.low hx.2.2
  exact (g.plusQ ((A.plus B).plus C).forget).up (by unfold finishCost; omega)

#print axioms doneAudit
#print axioms sideAudit
#print axioms finishAudit
end Rectangles.Analysis.Digits.Fast.RegularCount
