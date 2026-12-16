import FastDivisionRecipe

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m b a n c i k base : ℕ} {s : Bank w}

-- Loop over a contiguous range of addresses, reusing registers 2,3,5,7.
structure ScanState (b base n i : ℕ) (s : Bank w) : Prop where
  left : (s 0).val = n-i
  index : (s 1).val = i
  cursor : (s 4).val = base+i
  shift : (s 6).val = b

def advanceIndex : Block :=
  .one 3 ▷ .op .add 1 1 3 ▷ .op .add 4 4 3 ▷ .op .sub 0 0 3
def moved (s : Bank w) :=
  gate (gate (gate (set s 3 (wrap w 1)) .add 1 1 3) .add 4 4 3) .sub 0 0 3

theorem advanceIndexSpec (s : Bank w) (z : Word w) : Does z advanceIndex s (moved s) 4 :=
  .seq (.one ..) (.seq (.op ..) (.seq (.op ..) (.op ..)))

theorem succVal {x : Word w} (h : x.val = i) (hi : i+1 < 2^w) :
    (alu .add x (wrap w 1)).val = i+1 := by
  have he : x = (i:Word w) := by rw [← h,castVal]
  rw [addEq,he,wrapEq,← Nat.cast_add,valNat hi]

theorem predVal {x : Word w} (h : x.val = i) (hi : 0 < i) :
    (alu .sub x (wrap w 1)).val = i-1 := by
  have he : x = (i:Word w) := by rw [← h,castVal]
  have hx := h.symm.trans_lt x.isLt
  rw [subEq,he,wrapEq,← Nat.cast_sub hi,valNat (by omega : i-1 < 2^w)]

theorem ScanState.next (h : ScanState b base n i s) (hi : i < n) (hw : base+n < 2^w) :
    ScanState b base n (i+1) (gate (moved s) .sub 3 3 3) := by
  refine ⟨?_,?_,?_,h.shift⟩
  · exact (predVal h.left (by omega)).trans (by omega)
  · exact succVal h.index (by omega)
  · exact (succVal h.cursor (by omega)).trans (by omega)

def Column (w b a n c : ℕ) (u : Block) (f : ℕ → ℕ) :=
  ∀ (base i : ℕ) (s : Bank w) (z : Word w), a ≤ i → i < n → ScanState b base n i s →
    ∃ t k, Does z u s t k ∧ k ≤ c ∧ ScanState b base n i t ∧ t 2 = (f i:Word w)

def fillRange (u : Block) : Code := .loop 0 (.cpu u ⋆ₘ .write 4 2 ⋆ₘ .cpu advanceIndex)

theorem fillRangeSpec {u : Block} {f : ℕ → ℕ} (hcol : Column w b a n c u f)
    (hi : a ≤ i) (hk : i+k = n) (hm : base+n ≤ m) (hw : base+n < 2^w)
    (hs : ScanState b base n i s) (M : Mem w) :
    ∃ t T j, Run m (fillRange u) s M t T j ∧ j ≤ k*(c+8)+1 ∧ ScanState b base n n t ∧
      (∀ r, i ≤ r → r < n → T (base+r) = (f r:Word w)) ∧
      ∀ r, r < base+i ∨ base+n ≤ r → T r = M r := by
  induction k generalizing i s M with
  | zero =>
    rw [Nat.add_zero] at hk
    subst i
    exact ⟨s,M,1,.stop (hs.left.trans (Nat.sub_self _)),by simp,hs,
      fun _ h h' ↦ False.elim (by omega),fun _ _ ↦ rfl⟩
  | succ k ih =>
    have hin : i < n := by omega
    obtain ⟨v,j,hc,hj,hv,he⟩ := hcol base i s (M 0) hi hin hs
    let L := Function.update M (base+i) (v 2)
    have hwrite : Run m (.write 4 2) v M v L 1 := by
      have hh := Run.write (m:=m) v M 4 2 (hv.cursor.trans_lt (by omega))
      rw [hv.cursor] at hh
      exact hh
    obtain ⟨t,T,l,hr,hl,ht,hg,ho⟩ :=
      ih (by omega : a ≤ i+1) (by omega) (hv.next hin hw) L
    have hne : (s 0).val ≠ 0 := by rw [hs.left]; omega
    refine ⟨t,T,_,.more hne (.seq (.cpu hc) (.seq hwrite
      (.cpu (advanceIndexSpec v (L 0))))) hr,?_,ht,?_,?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro r hr hn
      rcases eq_or_lt_of_le hr with rfl|h
      · rw [ho _ (Or.inl (by omega))]
        exact (Function.update_self ..).trans he
      · exact hg _ h hn
    · intro r hr
      rw [ho _ (by omega)]
      exact Function.update_of_ne (by omega : r ≠ base+i) _ _

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
