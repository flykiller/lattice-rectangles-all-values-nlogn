import FastLedgerMagnitude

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
open Line.ZTransform
namespace Strand
open Spectrum

variable {R : α → Spectrum.Job}

theorem regular (hd : Num W.env (fun x ↦ (R x).depth))
    (hs : Scale.Sized W (fun x ↦ (R x).depth))
    (hb : Shift W.env (fun x ↦ (R x).bits))
    (source : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (R (q y)).length) →
      V U.env (fun y ↦ load (R (q y)).input (i y)))
    (root : ∀ {β : Type} {U : World β} {q : β → α} {i : β → ℕ}, Extends U W q →
      Num U.env i → (∀ y, i y < (R (q y)).length) →
      V U.env (fun y ↦ ZTransform.phase (R (q y)).period (R (q y)).roots (i y)))
    (unit : ∀ x i, ‖unpack (R x).bits
      (ZTransform.phase (R x).period (R x).roots i)‖ ≤ 2) :
    Access W R := by
  refine ⟨⟨hd,hs,?_⟩,hb,source,root⟩
  have hn : Num W.env (fun x ↦ (R x).length) := Scale.shift hd hs
  obtain ⟨a,ha⟩ := Estimate.column (v:=fun x i ↦ load (R x).input i) hn
    (fun v hi he ↦ Estimate.slow (source v hi he))
  obtain ⟨b,hb'⟩ := Estimate.exponent hb
  obtain ⟨d,hd'⟩ := hs
  refine ⟨a+2*d+b+3,?_⟩
  intro x hx
  refine ⟨_,le_rfl,?_⟩
  refine (nodeCap (R x).bits (a*precision (W.N x)+1) _ _ _ _ (R x).depth 0 1 (unit x) ?_ ?_).1
  · intro j hj
    rw [one_mul,zero_add]
    exact Estimate.norm (ha x hx j hj) _
  · have := precisionPos (W.N x)
    have h₁ := hb' x hx
    have h₂ := hd' x hx
    dsimp only at h₁ h₂
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega

def twiddle (m p B : ℕ) :=
  Array.ofFn fun i : Fin (2^m) ↦ (Digits.phase (2^m) (p*i.val)).eval B

theorem normTwiddle (m p B i : ℕ) :
    ‖unpack B (ZTransform.phase (2^m) (twiddle m p B) i)‖ ≤ 2 := by
  have hp : 0 < 2^m := by positivity
  rw [ZTransform.phase,twiddle,ZTransform.loadFn _ (Nat.mod_lt i hp)]
  have he := (goodPhase hp (p*(i%2^m))).accurate B
  refine (norm_le_norm_sub_add _ _).trans (add_le_add he le_rfl |>.trans ?_)
  rw [norm_pow,(primitiveRoot hp).norm'_eq_one hp.ne',one_pow]
  linarith only [stepSmall B]

end Strand
end Ledger
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
