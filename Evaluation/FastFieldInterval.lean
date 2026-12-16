import FastFieldEndpoint
import FastQueryCore

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open TransferWidth (Fr)
open Series (Fraction)
variable {L J D n q b k a c e N s l r B W : ℕ} {u : Vector VecZ n} {v : Fin n → VecZ}
  {z : VecZ} {w p : Bool} {T : Fields.Bank} {x : Single.Output × Single.Output}

def intervalCost (n q : ℕ) := 2*finishCost n q + 1

structure IntervalData (L J D n q N s k l r b B a c : ℕ) (w p : Bool)
    (z : VecZ) (v : Fin n → VecZ) (u : Vector VecZ n) (T : Fields.Bank)
    (x : Single.Output × Single.Output) : Prop where
  rows : RowSource (L+1) J D n N s a c z v u
  right : SideData (L+1) D n N s k r b x.1
  left : SideData (L+1) D n N s k (l-1) b x.2
  boxesRight : Remaining L n q N s B p T
    (Parts.side n N s k r b w p (bank n N a c z v u) x.1)
  boxesLeft : Remaining L n q N s B p T
    (Parts.side n N s k (l-1) b w p (bank n N a c z v u) x.2)

def finishBoth (h : IntervalData L J D n q N s k l r b B a c w p z v u T x) :
    Audit (L+1) (intervalCost n q)
      ⟨Online.finishQuery n q N s k l r b B w p (bank n N a c z v u) T x,0⟩ := by
  let R := finishAudit w _ h.boxesRight (sideAudit h.rows w p _ h.right)
  let A := finishAudit w _ h.boxesLeft (sideAudit h.rows w p _ h.left)
  exact (R.minusQ A).up (by unfold intervalCost; omega)

theorem normalized {t : Fraction} (h : Fr L t) : Direct.positive t = t := by
  rw [Direct.positive, ite_eq_right h.pos.ne', ite_eq_right (not_lt.mpr h.pos.le)]

def checkedAudit {g : Unit → Fraction} {K : ℕ}
    (h : l ≤ r → Audit L K ⟨g (),0⟩) :
    Audit L K ⟨Direct.checked l r g,0⟩ := by
  unfold Direct.checked
  split
  · rename_i hl
    have hh : Fr (Expr.width L K) (g ()) := (h hl).result.frac
    rw [normalized hh]
    exact h hl
  · exact (Audit.liftQ (x:=Parts.integer 0) (fitsNat (Nat.zero_le (2^L))).frac).up
      (Nat.zero_le _)

theorem checkedEmpty (hr : r < l) (g : Unit → Fraction) :
    Direct.checked l r g = ⟨0,0,1⟩ := by
  rw [Direct.checked,ite_eq_right (Nat.not_le.mpr hr)]

def intervalAudit
    (h : l ≤ r → IntervalData L J D n q N s k l r b B a c w p z v u T x) :
    Audit (L+1) (intervalCost n q)
      ⟨Direct.checked l r (fun _ =>
        Online.finishQuery n q N s k l r b B w p (bank n N a c z v u) T x),0⟩ :=
  checkedAudit (fun hr => finishBoth (h hr))

theorem intervalMachine
    (h : l ≤ r → IntervalData L J D n q N s k l r b B a c w p z v u T x)
    (hN : 2^32 ≤ N) (hn : N < 2^W) (hw : Expr.width (L+1) (intervalCost n q) + 1 < W) :
    let y := Direct.checked l r (fun _ =>
      Online.finishQuery n q N s k l r b B w p (bank n N a c z v u) T x)
    Fr (Expr.width (L+1) (intervalCost n q)) y ∧
    (r < l → y = ⟨0,0,1⟩) ∧
    ProductRuns N W (7 * intervalCost n q) (intervalAudit h).trace :=
  ⟨(intervalAudit h).result.frac,fun hr => checkedEmpty hr _,(intervalAudit h).machine hN hn hw⟩

#print axioms finishBoth
#print axioms checkedEmpty
#print axioms intervalMachine
end Rectangles.Analysis.Digits.Fast.RegularCount
