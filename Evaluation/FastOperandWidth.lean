import FastOperandNodes
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

open Rectangles.Paper
open scoped Fin.CommRing
open CyclicRow.Ram
attribute [local irreducible] Words.rowSlope Words.rowIntercept Words.boxSlope Words.boxIntercept
noncomputable def factor :=
  10000 + 4*matrixBits + 4*Nat.clog 2 orders + 4*orders +
    Words.rowSlope + Words.rowIntercept + Words.boxSlope + Words.boxIntercept

structure Sizes (N L : ℕ) : Prop where
  prec : precision N+6 ≤ L
  source : roundSize N (inputBits N) ≤ L
  sample : roundSize N (Regular.sampleBits N) ≤ L
  phase : phaseBits N+3 ≤ L
  leaf : signedBits N ≤ L
  node : nodeWidth N ≤ L
  row : Words.rowSigned N ≤ L
  box : Words.boxSigned N ≤ L

theorem sizes (hn : 2^32 ≤ N) : Sizes N (factor*precision N) := by
  have hn' : 2 ≤ N := by omega
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc := (precisions hn').2
  have hl := signedLinear hn'
  have hu := sampleWidth N
  have hm := nodeLinear hn'
  obtain ⟨hr,hb⟩ := Words.widths N
  have h1 := Nat.le_mul_of_pos_right matrixBits hp
  have h2 := Nat.le_mul_of_pos_right (Nat.clog 2 orders) hp
  have h3 := Nat.le_mul_of_pos_right orders hp
  have h4 := Nat.le_mul_of_pos_right Words.rowIntercept hp
  have h5 := Nat.le_mul_of_pos_right Words.boxIntercept hp
  have h6 : inputBits N ≤ phaseBits N := Nat.le_add_right _ _
  rw [add_mul,one_mul,mul_comm (precision N) orders] at hu
  unfold factor
  simp only [add_mul,mul_assoc]
  have he : orders * precision N ≤ (matrixBits + 109) * precision N :=
    Nat.mul_le_mul_right _ (Nodal.ordersUpper matrixBits)
  rw [Nat.add_mul matrixBits 109] at he
  have ho : orders * precision N = Nodal.steps * precision N + precision N := by
    rw [Nodal.orders,add_mul,one_mul]
  constructor <;> (try simp only [roundSize,margin,nodeWidth,Direct.bitsEq]) <;> omega

theorem enlarge {v : VecZ} (h : Fixed.fits b v) (hb : b ≤ a) : Fixed.fits a v := by
  have hg : (2:ℤ)^(b-1) ≤ 2^(a-1) := pow_le_pow_right₀ (by decide) (by omega)
  exact ⟨h.1.trans_le hg,h.2.trans_le hg⟩

def MachineRound (N W b : ℕ) (u : Code) :=
  let v := u.eval (b+(b+16))
  let p := program roundBlock
  Fits p N W N ∧ ∀ (s : CyclicRow.Ram.Bank W) (mem : ℕ → Word W), Holds s v → s 6 = ((b+16:ℕ):Word W) →
    ∃ (t : CyclicRow.Ram.Bank W) (c : ℕ), Runs p N (⟨0,s,mem⟩ : State W) ⟨roundBlock.len,t,mem⟩ 19 c ∧
      c ≤ 114*W ∧ CyclicRow.Ram.output t = (LeafBank.probe b (b+16) u).1

theorem machineRound {L W : ℕ} {u : Code} (hN : 2^32 ≤ N) (hs : Sizes N L)
    (hw : L+4 ≤ W) (hb : roundSize N b ≤ L) (hu : probeFits N b u) :
    MachineRound N W b u := by
  have hn : N < 2^W := Nat.lt_of_lt_of_le
    (by have he : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _; omega : N < 2^precision N)
    (Nat.pow_le_pow_right (by decide) (by have := hs.prec; omega))
  have hg : b+16 ≤ L := by unfold roundSize at hb; omega
  unfold MachineRound
  dsimp only
  constructor
  · refine ⟨le_rfl,hn,hn.le,?_,?_⟩
    · have h : (program roundBlock).length = 19 := by decide
      omega
    · intro r j h
      rw [program,List.mem_append] at h
      rw [program,List.length_append,emitLen,List.length_singleton]
      rcases h with h | h
      · have := legal _ _ h; omega
      · simp at h
  · intro s mem h h6
    have hh := CyclicRow.Width.shrinkFits (CyclicRow.Width.vector hu.2.1 hb) hg (w:=L+2) le_rfl
    obtain ⟨t,ht,ht',_⟩ := roundBlockSpec (mem 0) s h h6 (by omega) (by omega) hh
    obtain ⟨c,hc⟩ := ht.runs (show 0 < N by omega)
    have hq := CyclicRow.Width.vector hu.2.2 hb
    refine ⟨t,c,hc,(runBound (by omega) hc).trans (by ring_nf; omega),?_⟩
    change Holds t (LeafBank.probe b (b+16) u).1 at ht'
    rw [CyclicRow.Ram.output,ht'.1,ht'.2,decoded hq.1 (by omega),decoded hq.2 (by omega)]

