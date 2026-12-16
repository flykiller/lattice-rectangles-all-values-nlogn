import FastTapeGenPairs
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

open Tensor (Cap capTwo)
variable {p q : Family n} {d : Row n → ℕ}

theorem midReady (n : ℕ) :
    Ready (fun x : Row n => integer (2*x.z-1)) (fun x => 100*S x) := by
  have hp : Calc (row n) (fun x => x.z.toNat) := input 7 (by decide)
  have hm : Calc (row n) (fun x => (-x.z).toNat) := input 8 (by decide)
  have h1 : Calc (row n) (fun x => (2*x.z-1).toNat) := by
    have e : (fun x : Row n => (2*x.z-1).toNat) = fun x => 2*x.z.toNat-1 := by
      funext x; omega
    rw [e]; exact ((const _ 2).mul hp).sub (const _ 1)
  have h2 : Calc (row n) (fun x => (-(2*x.z-1)).toNat) := by
    have e : (fun x : Row n => (-(2*x.z-1)).toNat) =
        fun x => 2*(-x.z).toNat+1-2*x.z.toNat := by funext x; omega
    rw [e]; exact (((const _ 2).mul hm).add (const _ 1)).sub ((const _ 2).mul hp)
  refine ⟨h1.num.diff h2.num,?_,fun x => ⟨_,integral n _⟩⟩
  intro x
  have hb : x.b ≤ 90*S x+1 := x.hb
  have := lo x
  have ht := abs_le.mp x.hz
  have hg : (1:ℤ) ≤ 2^x.b := one_le_pow₀ (by decide)
  have ha : Cap (2*x.z-1).toNat (x.b+6) := by
    unfold Cap
    exact_mod_cast (show (((2*x.z-1).toNat):ℤ) ≤ 2^(x.b+6) by rw [pow_add]; omega)
  have hc : Cap (-(2*x.z-1)).toNat (x.b+6) := by
    unfold Cap
    exact_mod_cast (show (((-(2*x.z-1)).toNat):ℤ) ≤ 2^(x.b+6) by rw [pow_add]; omega)
  exact ((litOK ha).diffOK (litOK hc)).up (by omega)

def rounded (p q : Family n) (d : Row n → ℕ) (u : Family n) : Family n := fun x =>
  diff (times (lit 2) (times (u x) (lit (d x*2^x.b))))
    (times (integer (2*x.z-1)) (normF (p x) (q x)))

theorem PairReady.roundedOK (h : PairReady p q d) {u : Family n}
    (hu : Ready u (fun x => 22*S x)) :
    Ready (rounded p q d u) (fun x => 500*S x) := by
  have hc : ∀ x : Row n, Cap (d x*2^x.b) (113*S x) := by
    intro x
    have := lo x
    have hh : x.b ≤ 90*S x+1 := x.hb
    exact ((h.cap x).times (show Cap (2^x.b) x.b from le_rfl)).enlarge (by omega)
  have a := litReady (h.den.mul (expCalc n)) hc
  have b := litReady (const (row n) 2) (v:=fun _ => 1) (fun _ => capTwo)
  exact ((b.mul (hu.mul a)).sub ((midReady n).mul h.norm)).up (fun x => by have := lo x; omega)

theorem PairReady.both (h : PairReady p q d) :
    Ready (rounded p q d p) (fun x => 500*S x) ∧
    Ready (rounded p q d (fun x => diff (lit 0) (q x))) (fun x => 500*S x) := by
  have hz := litReady (const (row n) 0) (v:=fun _ => 0) (fun _ => Nat.zero_le _)
  exact ⟨h.roundedOK (h.re.up (fun _ => by omega)),
    h.roundedOK ((hz.sub h.im).up (fun x => by have := lo x; omega))⟩

