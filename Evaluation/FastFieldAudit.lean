import FastFieldCore
import FastRegMachine

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Interp (Ball)
open Regular (natZ powerZ sumZ)
open TransferWidth (Fr Scalar)
open Series (Fraction)
open Expr (width)

variable {L D E n m k N W : ℕ} {a b : Ball} {x y : Fraction}

theorem oppositeBound (h : Fr L x) : Fr L (Series.opposite x) :=
  ⟨by simpa only [Series.opposite,Scalar,CyclicRow.Width.Small,abs_neg] using h.re,
   by simpa only [Series.opposite,Scalar,CyclicRow.Width.Small,abs_neg] using h.im,h.den,h.pos⟩

theorem widthMono (h : D ≤ E) : width L D ≤ width L E :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _

/-- A trace indexed by the actual output, with a bound on the number of
    binary ball operations. Its products include both fraction and cap arithmetic. -/
structure Audit (L k : ℕ) (x : Ball) where
  trace : Pairs
  result : Fits (width L k) x
  length : trace.length ≤ 7*k
  safe : Safe (width L k) trace

namespace Audit

def input (h : Fits L a) : Audit L 0 a :=
  ⟨[],by simpa only [width, Nat.mul_zero,Nat.add_zero] using h, by simp,
    by intro p hp; simp at hp⟩

def up (h : Audit L D a) (hle : D ≤ E) : Audit L E a :=
  ⟨h.trace,h.result.up (widthMono hle),h.length.trans (Nat.mul_le_mul_left 7 hle),
    h.safe.up (widthMono hle)⟩

def combine (o : Op) (h : Audit L D a) (g : Audit L E b) :
    Audit L (D+E+1) (o.apply a b) := by
  have he : width L (D+E+1) = width L D + width L E + 2 := by unfold width; ring
  refine ⟨h.trace ++ g.trace ++ ops o a b, (opFits o h.result g.result).up he.ge, ?_, ?_⟩
  · rw [List.length_append, List.length_append]
    have := h.length
    have := g.length
    have := opCount o a b
    omega
  · rw [he]
    exact ((h.safe.up (by omega)).append (g.safe.up (by omega))).append
      (opSafe o h.result g.result)

def mul (h : Audit L D a) (g : Audit L E b) : Audit L (D+E+1) (a.product b) :=
  combine .product h g

def plus (h : Audit L D a) (g : Audit L E b) : Audit L (D+E+1) (a.plus b) :=
  combine .plus h g

def neg (h : Audit L D a) : Audit L D a.neg :=
  ⟨h.trace,⟨oppositeBound h.result.frac,h.result.cap⟩,h.length,h.safe⟩

def pow (h : Fits L a) : (j : ℕ) → Audit L j (powerZ a j)
  | 0 => input (fitsNat Nat.one_le_two_pow)
  | j+1 => (pow h j).mul (input h)

def sum {f : ℕ → Ball} (n : ℕ) (h : ∀ i < n, Audit L k (f i)) :
    Audit L (n*(k+1)) (sumZ f n) := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact input (fitsNat (Nat.zero_le _))
  | succ n ih =>
    exact ((ih (fun i hi => h i (by omega))).plus (h n (by omega))).up
      (by rw [Nat.succ_mul]; omega)

def liftQ (h : Fr L x) : Audit L 0 ⟨x,0⟩ := input ⟨h,Nat.zero_le _⟩

def forget (h : Audit L D a) : Audit L D ⟨a.out,0⟩ :=
  ⟨h.trace, ⟨h.result.frac,Nat.zero_le _⟩,h.length,h.safe⟩

def plusQ (h : Audit L D ⟨x,0⟩) (g : Audit L E ⟨y,0⟩) :
    Audit L (D+E+1) ⟨Parts.plus x y,0⟩ := (h.plus g).forget

def timesQ (h : Audit L D ⟨x,0⟩) (g : Audit L E ⟨y,0⟩) :
    Audit L (D+E+1) ⟨Parts.timesQ x y,0⟩ := (h.mul g).forget

def minusQ (h : Audit L D ⟨x,0⟩) (g : Audit L E ⟨y,0⟩) :
    Audit L (D+E+1) ⟨Parts.minus x y,0⟩ := (h.plus g.neg).forget

def powQ (h : Fr L x) : (j : ℕ) → Audit L j ⟨Parts.powerQ x j,0⟩
  | 0 => liftQ (x:=Parts.integer 1) (fitsNat Nat.one_le_two_pow).frac
  | j+1 => (powQ h j).timesQ (liftQ h)

def sumQ {f : ℕ → Fraction} (n : ℕ) (h : ∀ i < n, Audit L k ⟨f i,0⟩) :
    Audit L (n*(k+1)) ⟨Parts.sumQ f n,0⟩ := by
  induction n with
  | zero =>
    rw [zero_mul]
    exact liftQ (x:=Parts.integer 0) (fitsNat (Nat.zero_le _)).frac
  | succ n ih =>
    exact ((ih (fun i hi => h i (by omega))).plusQ (h n (by omega))).up
      (by rw [Nat.succ_mul]; omega)

theorem machine (h : Audit L k a) (hN : 2^32 ≤ N) (hn : N < 2^W)
    (hw : width L k + 1 < W) : ProductRuns N W (7*k) h.trace :=
  runPairs hN hn hw h.safe h.length

end Audit

theorem affine (L k P : ℕ) (hp : 0 < P) : width (L*P) k ≤ width L k * P := by
  have h := Nat.mul_le_mul_right k (show L*P+2 ≤ (L+2)*P by rw [Nat.add_mul]; omega)
  unfold width
  rw [Nat.add_mul L, Nat.mul_right_comm (L+2)]
  exact Nat.add_le_add_left h _

#print axioms Audit.machine
#print axioms affine
end Rectangles.Analysis.Digits.Fast.RegularCount
