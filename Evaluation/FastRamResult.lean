import FastRamExecution
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


theorem outputEq (s : Bank w) (h : Holds s ((Digits.phase n i).eval H))
    (hn : 0 < n) (hh : H ≤ R) (hw : 22*R+1800 ≤ w) :
    output s = (Digits.phase n i).eval H := by
  have hc : Tensor.Cap (Digits.phase n i).bound 0 := Tensor.capOne
  have hq := (Width.outOf (goodPhase hn i) hc (w:=R) (B:=H) (by omega)).2.2
  have hv := Width.vector hq le_rfl
  rw [output,h.1,h.2,decoded hv.1 (by omega),decoded hv.2 (by omega)]

def inputs (w H n i : ℕ) (mem : ℕ → Word w) : ℕ → Word w :=
  fun a => match a with
    | 0 => wrap w H
    | 1 => wrap w n
    | 2 => wrap w i
    | _ => mem a

-- No phase data, pi approximation, multiplication or division table is supplied.
theorem phaseRuns (s : Bank w) (mem : ℕ → Word w)
    (hN : 3 ≤ N) (hnw : N < 2^w) (hi : i ≤ n) (hn : 0 < n)
    (hs : n ≤ 2^R) (hh : H ≤ R) (hw : 22*R+1800 ≤ w) :
    Fits phaseProgram N w N ∧
    ∃ (t : State w) (k b : ℕ), Runs phaseProgram N (⟨0,s,inputs w H n i mem⟩ : State w) t k b ∧
      k ≤ 128*w^2 ∧ b ≤ 768*w^3 ∧ t.mem = inputs w H n i mem ∧
      output t.reg = (Digits.phase n i).eval H ∧
      ‖unpack H (output t.reg) - root n ^ i‖ ≤ stepSize H := by
  obtain ⟨t,k,b,hr,hk,hm,hu⟩ := execute s (inputs w H n i mem) (H:=H) rfl rfl rfl
    hN hi hn hs hh hw
  have hc := hk.trans (ticksBound hh hw)
  have he := outputEq _ hu hn hh hw
  have hb := (runBound (by omega) hr).trans (Nat.mul_le_mul_left _ hc)
  exact ⟨phaseFits hnw (by omega),t,k,b,hr,hc,hb.trans_eq (by ring),hm,he,by
    rw [he]; exact (goodPhase hn i).accurate H⟩

theorem wideEnough (hN : 3 ≤ N) (n : ℕ) :
    22*Width.limit n N+1800 ≤ Width.widthAt n N := by
  have hp : 3 ≤ precision N := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) (N+2)
    by_contra! h
    have hm := Nat.pow_le_pow_right (by decide : 0 < 2) (show precision N ≤ 2 by omega)
    unfold precision at hm
    omega
  have ha : 2*Width.limit n N ≤ Width.coefficient n*precision N := by
    calc
      _ = 700*((n+1)*(2*(precision N+32)))*(4*n+1) := by
        unfold Width.limit Width.scale; ring
      _ ≤ 700*((n+1)*(33*precision N))*(4*n+1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
      _ = _ := by unfold Width.coefficient; ring
  rw [Width.widthAt,Width.wordFactor,add_mul,mul_assoc]
  omega

theorem rowPhase (hN : 2^32 ≤ N) (hn : 0 < n) (hi : i ≤ n) (hh : H ≤ Width.limit n N)
    (s : Bank (Width.widthAt n N)) (mem : ℕ → Word (Width.widthAt n N)) :
    let w := Width.widthAt n N
    Fits phaseProgram N w N ∧
    ∃ (t : State w) (k b : ℕ), Runs phaseProgram N (⟨0,s,inputs w H n i mem⟩ : State w) t k b ∧
      k ≤ (128*(Width.wordFactor n)^2)*(precision N)^2 ∧
      b ≤ (768*(Width.wordFactor n)^3)*(precision N)^3 ∧
      t.mem = inputs w H n i mem ∧ output t.reg = (Digits.phase n i).eval H ∧
      ‖unpack H (output t.reg) - root n ^ i‖ ≤ stepSize H := by
  have hs : n ≤ 2^Width.limit n N := by
    have ht := Width.scaleLo n N
    apply le_trans (Nat.lt_two_pow_self (n:=n)).le
    apply Nat.pow_le_pow_right (by decide)
    rw [Width.limit,Nat.mul_succ]; omega
  have hw : N < 2^Width.widthAt n N := (Width.compareFits n N).2.1
  obtain ⟨hf,t,k,b,hr,hk,hb,hm,he⟩ := phaseRuns s mem (by omega : 3 ≤ N)
    hw hi hn hs hh (wideEnough (by omega) n)
  exact ⟨hf,t,k,b,hr,hk.trans_eq (by unfold Width.widthAt; ring),
    hb.trans_eq (by unfold Width.widthAt; ring),hm,he⟩

