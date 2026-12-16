import FastAdaptiveModes
import FastIntervalPoints

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open TransferWidth (Fr)
variable {C m n q N s l r a A : ℕ} {x : Single.Output × Single.Output} {w p : Bool}

def finishValue (m n q N s l r a A : ℕ) (w p : Bool) (x : Single.Output × Single.Output) :=
  let v := nodeSamples n N w
  let b := Catalogue.sampleWidth n N
  Direct.checked l r (fun _ ↦ Online.finishQuery n q N s (coeffBits N+2) l r
    (Catalogue.leafWidth m n N) (Catalogue.width n q N) w p
    (Regular.build n N a b v) (Fields.build n N A b v) x)

def bothInputs (L n q N : ℕ) (x : Single.Output × Single.Output) : Prop :=
  endpointInput L n q N x.1 ∧ endpointInput L n q N x.2

-- Keep the trace of the two evaluations and their subtraction. On empty
-- intervals checkedAudit takes the zero branch, so this trace is empty.
def finishTrace (h : readyPacket (C*precision N) m n q N s a A w) (hr : r ≤ N.sqrt)
    (hx : bothInputs (C*precision N) n q N x) (l : ℕ) (p : Bool) : Pairs :=
  (intervalAudit (fun hl : l ≤ r ↦ PacketSource.interval h hx.1 hx.2 hl hr w p)).trace

def finishBudget (C n q N l r : ℕ) (y : Series.Fraction) (ps : Pairs) : Prop :=
  let P := precision N
  let D := queryFactor n q C
  let W := D*P
  let K := 7 * intervalCost n q
  let E := Expr.width (packetWidth n (C*P)+1) (intervalCost n q)
  E + 1 < W ∧ Fr E y ∧
  (r < l → y = ⟨0,0,1⟩ ∧ ps = []) ∧ ProductRuns N W K ps ∧
    ps.length*(10*W+3) ≤ K*(10*D+3)*P ∧
    ps.length*(6*W*(10*W+3)) ≤ K*(6*D*(10*D+3))*P^2

theorem Audit.traceCast {L k : ℕ} {u v : Interp.Ball} (hv : u = v)
    (e : Audit L k u = Audit L k v) (t : Audit L k v) :
    (e.mpr t).trace = t.trace := by
  subst v
  rfl

theorem finishTrace.empty (h : readyPacket (C*precision N) m n q N s a A w) (hr : r ≤ N.sqrt)
    (hx : bothInputs (C*precision N) n q N x) (hl : r < l) (p : Bool) :
    finishTrace h hr hx l p = [] := by
  unfold finishTrace intervalAudit checkedAudit
  split
  · omega
  · refine (Audit.traceCast ?_ _ _).trans ?_
    · rw [checkedEmpty hl]
    · rfl

theorem finishBuilt (hN : 2^32 ≤ N)
    (h : readyPacket (C*precision N) m n q N s a A w) (hr : r ≤ N.sqrt)
    (hx : bothInputs (C*precision N) n q N x) (l : ℕ) (p : Bool) :
    finishBudget C n q N l r (finishValue m n q N s l r a A w p x) (finishTrace h hr hx l p) := by
  have hh := PacketSource.uniform (l:=l) (x:=x) h hN hr (fun _ ↦ hx.1) (fun _ ↦ hx.2) w p
  obtain ⟨hv,he,hm,hc⟩ := hh
  exact ⟨queryRoom n q C _ (precisionPos N),hv,
    fun hl ↦ ⟨he hl, finishTrace.empty h hr hx hl p⟩,hm,hc⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
