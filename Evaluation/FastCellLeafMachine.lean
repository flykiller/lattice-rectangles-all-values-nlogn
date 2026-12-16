import FastCellLeafRead

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w c b : ℕ} 

namespace Cells.Leaf
open Line Line.Fixed Level

def divisionScale := Batch.scale 2 parts + 3

def guarantee (a c b N m x l : ℕ) (s : Bank w) (M : Mem w) : Prop :=
  let u := Batch.code (address b) a c 52 parts
  Fits u.program N w m ∧
  ∃ (st : State w) (t j : ℕ),
    Runs u.program m (⟨0,s,M⟩ : State w) st t j ∧
    t ≤ Batch.charge (address b) a c 52 parts + 1 ∧ j ≤ 6*w*t ∧
    Ready m N st.reg st.mem ∧
    keyFrom st.mem = Short.key N x (denominator N) l ∧
    (∀ A, item st.mem A = (Level.leaf N x l A).data) ∧
    ∀ i ≥ 9, i < 52 ∨ 52 + Batch.depth parts ≤ i → st.mem i = M i

theorem machine (hb : 9 ≤ b) (hu : b < 52) (hc : divisionScale ≤ c) :
    ∃ B, ∀ a ≥ B, divideWidth c ≤ a ∧
    ∀ N, 2^32 ≤ N → ∀ m x l, x < grid N → l ≤ N.sqrt →
    ∀ (s : Bank (a*precision N)) (M : Mem (a*precision N)),
      Ready m N s M → Parameters N x M → (M b).val = l → guarantee a c b N m x l s M := by
  obtain ⟨B,h⟩ := Batch.uniform parts (address b) (by decide : 9 ≤ 52) room
    (show Batch.scale 2 parts + 3 ≤ c from hc)
  refine ⟨B,?_⟩
  intro a ha
  obtain ⟨hd,hb'⟩ := h a ha
  refine ⟨hd,?_⟩
  intro N hn m x l hx hl s M ht hp he
  have hw : 0 < a*precision N := by
    have h₁ : 0 < c := (by unfold divisionScale at hc; omega)
    have h₂ := (widthFacts h₁ hd).1
    have h₃ : 0 < precision N := Nat.clog_pos (by decide) (by omega)
    exact Nat.mul_pos (by omega) h₃
  obtain ⟨hf,st,t,j,hr,hk,hj,hs,hv,hq⟩ := hb' N hn m s M ht _ (load hp hb hu he)
    (validParts N x l) (inputBound hn hx hl)
  rw [evalParts] at hv
  obtain ⟨h1,h2⟩ := read hw hv
  exact ⟨hf,st,t,j,hr,hk,hj,hs,h1,h2,hq⟩

end Cells.Leaf

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
