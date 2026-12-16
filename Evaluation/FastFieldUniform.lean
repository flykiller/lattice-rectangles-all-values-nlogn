import FastFieldSources

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open Interp (Ball)
open TransferWidth (Fr)

def packetFactor (n C : ℕ) := multiplier n C C + (n+16)*(C+4) + 95*C + 1

theorem packetLinear (n C P : ℕ) (hp : 0 < P) :
    packetWidth n (C*P)+1 ≤ packetFactor n C * P := by
  have hr := wordRoom n C C P hp
  have hi : inputWidth n (C*P) ≤ (n+16)*(C+4)*P := by
    unfold inputWidth
    rw [Nat.mul_assoc, Nat.add_mul C]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold packetWidth packetFactor
  rw [Nat.add_mul _ 1 P, Nat.add_mul _ (95*C) P, Nat.add_mul (multiplier n C C) _ P, Nat.mul_assoc 95]
  omega

def queryFactor (n q C : ℕ) := Expr.width (packetFactor n C) (intervalCost n q) + 2

theorem queryRoom (n q C P : ℕ) (hp : 0 < P) :
    Expr.width (packetWidth n (C*P)+1) (intervalCost n q) + 1 < queryFactor n q C*P := by
  have h := packetLinear n C P hp
  have hmono (k : ℕ) : Expr.width (packetWidth n (C*P)+1) k ≤ Expr.width (packetFactor n C*P) k :=
    Nat.add_le_add h (Nat.mul_le_mul_right _ (Nat.add_le_add_right h 2))
  have hh := (hmono (intervalCost n q)).trans (affine _ _ _ hp)
  unfold queryFactor
  rw [Nat.add_mul _ 2]
  omega

theorem ProductRuns.cost {N W k A P : ℕ} {ps : Pairs} (h : ProductRuns N W k ps)
    (hp : 0 < P) (hw : W = A*P) :
    ps.length*(10*W+3) ≤ k*(10*A+3)*P ∧
    ps.length*(6*W*(10*W+3)) ≤ k*(6*A*(10*A+3))*P^2 := by
  subst W
  have hu : 10*(A*P)+3 ≤ (10*A+3)*P := by
    rw [Nat.add_mul, Nat.mul_assoc 10]
    omega
  exact ⟨h.2.2.1.trans ((Nat.mul_le_mul_left k hu).trans_eq (by ring)),
    h.2.2.2.trans ((Nat.mul_le_mul_left k (Nat.mul_le_mul_left _ hu)).trans_eq (by ring))⟩

/-- This counts the actual multiplication trace for the final part of the interval
    query. Inputs must already be in registers for each multiplication. -/
theorem PacketSource.uniform {n q C N s k b B a A c l r : ℕ}
    {z Z : VecZ} {v : Fin n → VecZ} {u U : Vector VecZ n} {inv : Ball}
    {x : Single.Output × Single.Output}
    (h : PacketSource (C*precision N) n q N s k b B a A c z Z v u U inv)
    (hN : 2^32 ≤ N) (hr : r ≤ N.sqrt)
    (hx : l ≤ r → endpointInput (C*precision N) n q N x.1)
    (hy : l ≤ r → endpointInput (C*precision N) n q N x.2) (w p : Bool) :
    let P := precision N
    let D := queryFactor n q C
    let W := D*P
    let K := 7 * intervalCost n q
    let y := Direct.checked l r (fun _ => Online.finishQuery n q N s k l r b B w p
      (bank n N a c z v u) (fieldBank n N A c Z v U inv) x)
    let ps := (intervalAudit (fun hl : l ≤ r => h.interval (hx hl) (hy hl) hl hr w p)).trace
    Fr (Expr.width (packetWidth n (C*P)+1) (intervalCost n q)) y ∧
    (r < l → y = ⟨0,0,1⟩) ∧ ProductRuns N W K ps ∧
    ps.length*(10*W+3) ≤ K*(10*D+3)*P ∧
    ps.length*(6*W*(10*W+3)) ≤ K*(6*D*(10*D+3))*P^2 := by
  intro P D W K y ps
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hw := queryRoom n q C (precision N) hp
  have hn : N < 2^W := by
    have ht : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    have hf : 2 ≤ queryFactor n q C := Nat.le_add_left _ _
    have := Nat.mul_le_mul_right (precision N) hf
    exact (show N < 2^precision N by omega).trans_le
      (Nat.pow_le_pow_right (by decide) (by unfold W D P; omega))
  have H := fun hl : l ≤ r => h.interval (hx hl) (hy hl) hl hr w p
  obtain ⟨ho,he,ht⟩ := intervalMachine H hN hn hw
  exact ⟨ho,he,ht,ht.cost hp rfl⟩

#print axioms packetLinear
#print axioms queryRoom
#print axioms ProductRuns.cost
#print axioms PacketSource.uniform
end Rectangles.Analysis.Digits.Fast.RegularCount
