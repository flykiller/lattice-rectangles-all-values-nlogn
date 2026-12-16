import FastIntervalPoints
import FastAdaptiveModes

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open InterpWidth (packetW)
variable {C d N n L M : ℕ}

-- All upper bounds below are for the same two endpoint reads.
structure ReaderRoom (n N L M : ℕ) : Prop where
  chart : 151*precision N ≤ M
  columns : packetW n L ≤ M
  far : 191*L+2 ≤ M
  box : Words.boxSigned N + 1 ≤ M
  leaf : L ≤ M
  single : 8*(256*precision N+3)+35 ≤ M

noncomputable def readerFactor (n d : ℕ) :=
  max (max (packetW n 1*d) (191*d+2)) (max (Words.boxSlope + Words.boxIntercept + 1) 2107)

theorem readerRoom (h : readerFactor n d ≤ C) (hl : 32 ≤ d*precision N) :
    ReaderRoom n N (d*precision N) (C*precision N) := by
  have hp := precisionPos N
  have hb := signedBoxLinear N
  obtain ⟨hlf,hrt⟩ := max_le_iff.mp h
  obtain ⟨hc,hf⟩ := max_le_iff.mp hlf
  obtain ⟨hx,ht⟩ := max_le_iff.mp hrt
  have hc' := Nat.mul_le_mul_right (precision N) hc
  have hf' := Nat.mul_le_mul_right (precision N) hf
  have hx' := Nat.mul_le_mul_right (precision N) hx
  have ht' := Nat.mul_le_mul_right (precision N) ht
  rw [Nat.mul_assoc] at hc'
  rw [Nat.add_mul, Nat.mul_assoc] at hf'
  rw [Nat.add_mul, Nat.one_mul] at hx'
  exact ⟨by omega, (poleLinear n _ (by omega)).trans hc', by omega,
    by omega, by omega, by omega⟩

theorem ModeData.ready {T : ℕ → RowTables} {A : Bool → Bool → ℕ → PreparedZ}
    (h : ModeData n T A) (m q d : ℕ) :
    ∃ C : ℕ, ∀ w p N s, 2^32 ≤ N → s < grid N → 32 ≤ d*precision N →
      ReaderRoom n N (d*precision N) (C*precision N) ∧
      readyPacket (C*precision N) m n q N s (regularDigits n N w (T N))
        (fieldDigits n q N w (A w p N)) w := by
  obtain ⟨c,hc,hr⟩ := h.packets m q (readerFactor n d)
  exact ⟨c,fun w p N s hn hs hl ↦ ⟨readerRoom hc hl,hr w p N s hn hs⟩⟩

end Rectangles.Analysis.Digits.Fast.RegularCount
