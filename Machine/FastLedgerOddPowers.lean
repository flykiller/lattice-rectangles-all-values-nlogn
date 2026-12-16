import FastLedgerTrialRun

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k L K C : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open World hiding env
open Calc SeriesWork Cells.Setup.Frame
namespace Ledger
open Poles Finset
variable {α β γ : Type} {X Y : Frame α} {x : α} {W : World α} {U : World β}
variable {d e : Codec ℕ} {n p t : α → ℕ} {q : β → α}
namespace Group
open Machine Machine.Mixed
variable {e' d' l r p' : ℕ}

namespace Powers
open Factors Trial
variable {b : α → ℕ} {a' : α → ℕ}

def width (p q : ℕ) := q - q/p
def rootAt (p q : ℕ) := (val (OddAxis.search p).1^(q/p) % q * (p+1)) % q

def signAt (q i : ℕ) := if i/(q/4)=0 then 1 else q-1
def binaryAt (q i : ℕ) := (signAt q i * (5^(i%(q/4)) % q)) % q
def residue (p q i : ℕ) :=
  if p = 2 then binaryAt q i else (rootAt p q)^i % q

theorem widthEq (hp : p'.Prime) (k : ℕ) :
    width p' (p'^(k+1)) = (p'^(k+1)).totient := by
  rw [Nat.totient_prime_pow_succ hp,width,pow_succ,Nat.mul_div_cancel _ hp.pos,
    Nat.mul_sub,Nat.mul_one]

theorem rootEq (hp : p'.Prime) (k : ℕ) :
    rootAt p' (p'^(k+1)) = val (OddAxis.generator p' k) := by
  let : NeZero (p'^(k+1)) := ⟨(pow_pos hp.pos _).ne'⟩
  have he : p'^(k+1)/p'=p'^k := by rw [pow_succ,Nat.mul_div_cancel _ hp.pos]
  unfold rootAt OddAxis.generator Poles.val
  rw [he,Units.val_mul,ZMod.val_mul]
  simp only [OddAxis.raised,OddAxis.principal,Units.val_pow_eq_pow_val,ZMod.coe_unitOfCoprime,
    ← Nat.cast_pow,ZMod.val_natCast,Nat.mul_mod_mod]
  rfl

theorem oddEq (hp : p'.Prime) (ho : p' ≠ 2) (k : ℕ)
    (i : Ix (primeAxes hp k).shape) :
    residue p' (p'^(k+1)) i.val = val ((primeAxes hp k).code.symm i) := by
  rw [residue,ite_eq_right ho,rootEq hp,← Trial.valPow (pow_pos hp.pos _)]
  revert i
  rw [primeAxes,dite_eq_right ho]
  intro i
  rfl

end Powers
end Group
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
