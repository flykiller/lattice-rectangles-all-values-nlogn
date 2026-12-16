import FastDivisionBegin

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m i n b N : ℕ} {s : Bank w}

-- Recover N from the final index and cursor, then restore the multiplier's registers.
def restoreTables : Block :=
  .op .sub 4 4 1 ▷ .one 3 ▷ .op .shr 0 4 3 ▷ .op .add 7 0 3 ▷ .op .sub 0 0 3 ▷
    .op .shl 5 3 6 ▷ .op .sub 5 5 3

def midpoint (s : Bank w) :=
  gate (set (gate s .sub 4 4 1) 3 (wrap w 1)) .shr 0 4 3

def restored (s : Bank w) :=
  gate (gate (gate (gate (midpoint s) .add 7 0 3) .sub 0 0 3) .shl 5 3 6) .sub 5 5 3

theorem midpointVal (hs : ScanState b (tableSpace N) n i s) (hw : 0 < w) :
    (midpoint s 0).val = N+1 := by
  have he : (alu .sub (s 4) (s 1)).val = tableSpace N := by
    rw [subWordVal _ _ (by rw [hs.index,hs.cursor]; omega),hs.cursor,hs.index,Nat.add_sub_cancel]
  change (alu .shr (alu .sub (s 4) (s 1)) (wrap w 1)).val = _
  rw [wrapEq,Nat.cast_one,half hw,he,tableSpace]
  omega

theorem restoreTablesSpec (hs : ScanState b (tableSpace N) n i s) (hb : b < w)
    (z : Word w) : Does z restoreTables s (restored s) 7 ∧
    (restored s 0).val = N ∧ Registers N b (restored s) := by
  have hm := midpointVal hs (by omega)
  have he : tableSpace N+i < 2^w := hs.cursor.symm.trans_lt (s 4).isLt
  have hn : N+2 < 2^w := by unfold tableSpace at he; omega
  refine ⟨.seq (.op ..) (.seq (.one ..) (.seq (.op ..) (.seq (.op ..)
    (.seq (.op ..) (.seq (.op ..) (.op ..)))))),?_,hs.shift,?_,?_⟩
  · exact (predVal hm (by omega)).trans (Nat.add_sub_cancel _ _)
  · exact predVal (radixVal hs.shift hb) (by unfold radix; positivity)
  · exact succVal hm hn

def extraTables : Code :=
  .cpu startTables ⋆ₘ fillRange digitColumn ⋆ₘ .cpu resetLength ⋆ₘ
    fillRange seedColumn ⋆ₘ .cpu restoreTables

def extraTicks (b : ℕ) :=
  4+(radix b*(5*b+4+8)+1+(2+(radix b*(9*radix b+8+8)+1+7)))

structure AuxData (N b : ℕ) (M : Mem w) : Prop where
  length : ∀ i < radix b, M (tableSpace N+i) = (bitLength i:Word w)
  seed : Seeds b (fun i ↦ M (tableSpace N+i))

theorem extraTablesSpec (hs : Registers N b s) (h0 : (s 0).val = N)
    (hb : b < w) (hu : radix b ^ 2 < 2^w) (hm : tableSpace N + 2*radix b ≤ m)
    (hw : tableSpace N+2*radix b < 2^w) (M : Mem w) :
    ∃ t T j, Run m extraTables s M t T j ∧ j ≤ extraTicks b ∧ (t 0).val = N ∧
      Registers N b t ∧ AuxData N b T ∧
      ∀ i, i < tableSpace N ∨ tableSpace N + 2*radix b ≤ i → T i = M i := by
  obtain ⟨hc,ha⟩ := startTablesSpec hs h0 (by omega) hb (M 0)
  obtain ⟨v,V,l,h₁,hl,hv,hL,hV⟩ := fillRangeSpec (m:=m)
    (lengthColumn (by omega : 0 < w) b) le_rfl (Nat.zero_add _) (by omega) (by omega) ha M
  obtain ⟨hd,hx⟩ := resetLengthSpec hv hb (V 0)
  obtain ⟨u,T,k,h₂,hk,hu',hS,hT⟩ := fillRangeSpec (k:=radix b)
    (quotientColumn hb hu) le_rfl (by omega) hm hw hx V
  obtain ⟨he,hn,ht⟩ := restoreTablesSpec hu' hb (T 0)
  refine ⟨_,T,_,.seq (.cpu hc) (.seq h₁ (.seq (.cpu hd) (.seq h₂ (.cpu he)))),
    ?_,hn,ht,⟨?_,?_⟩,?_⟩
  · unfold extraTicks
    omega
  · intro i hi
    rw [hT _ (Or.inl (by omega)),hL _ (Nat.zero_le _) hi]
  · intro i hi hu
    exact hS i hi hu
  · intro i hi
    exact (hT i (by omega)).trans (hV i (by omega))

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
