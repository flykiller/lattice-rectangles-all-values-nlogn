import FastTransferPile
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

attribute [local irreducible] Catalogue.makeLine Transfer.line

theorem bankCap (hs : Size N L) (hb : 2^(7*L) ≤ b)
    (hc : ChildOK b C) (ht : tracked N L d D w p C) :
    BankOK (b*2^L) (built N d D w p C) := by
  let A := Catalogue.makeLine Catalogue.columns
  let z := NodeEval.nodes N
  let m := localSize N d
  let k := coeffBits N+2
  let f := Transfer.roll A (Direct.bits N) k N d D m w p z C
  let rows := Transfer.rolled A (Direct.bits N) k N d D m w p z C
  have fresh (j : ℕ) (hj : j < N.sqrt/d) (t : ℕ) :
      PileOK b (inheritZ N t ((j+1)*d) C ++
        [(m,fit A (Direct.bits N) k (changeAt N d D j t w p C))]) := by
    intro x hx
    rcases List.mem_append.mp hx with ha|ha
    · exact inherited hc _ _ _ x ha
    · rw [List.mem_singleton] at ha
      subst x
      intro i
      simp only [fit,tabGet _ _ i.isLt]
      exact (ofBits (((ht j hj t).2 i).2.2.2)).up hb
  have run (i : ℕ) (hi : i ≤ N.sqrt/d) (j : ℕ) :
      PileOK (b*i) ((rows i).getD j []) := by
    induction i generalizing j with
    | zero => simp [rows,Transfer.rolled,PileOK]
    | succ i ih =>
      change PileOK (b*(i+1)) ((f i (rows i)).getD j [])
      unfold f Transfer.roll
      by_cases hj : j < 16*N.sqrt*m
      · rw [tabGet _ _ hj,Nat.mul_succ]
        dsimp only
        split
        · exact (fresh i hi (Transfer.rep N m j)).up (Nat.le_add_left _ _)
        · exact mergeOK (ih (by omega) j) (fresh i hi (Transfer.rep N m j))
      · simp [Array.getD_eq_getD_getElem?,hj,PileOK]
  intro i j
  change PileOK _ (((Level.fill f (N.sqrt/d)).getD i #[]).getD j [])
  rw [fillEq]
  by_cases hi : i ≤ N.sqrt/d
  · rw [scanEq (#[] : RowZ) f rows rfl (fun _ => rfl) hi]
    have hn : i ≤ N := hi.trans ((Nat.div_le_self _ _).trans (Nat.sqrt_le_self N))
    exact (run i hi j).up (Nat.mul_le_mul_left b (hn.trans
      ((precisionBound N).trans (Nat.pow_le_pow_right (by decide) (by have := hs.prec; omega)))))
  · have ho : ¬ i < (Line.scan #[] f (N.sqrt/d)).size := by rw [scanSize]; omega
    have ho' : (Line.scan #[] f (N.sqrt/d)).getD i #[] = #[] := by
      rw [Array.getD_eq_getD_getElem?,getElem?_neg (Line.scan #[] f (N.sqrt/d)) i ho]
      rfl
    rw [ho']
    simp [PileOK]

def stageOK (N L d D h : ℕ) (w p : Bool) (C : ChildZ) :=
  tracked N L d D w p C ∧ BankOK (2^((7+h+1)*L)) (built N d D w p C)

theorem oneStage (hn : 2^32 ≤ N) (hs : Size N L) (hv : Visits N d D C)
    (hc : ChildOK (2^((7+h)*L)) C) (w p : Bool) : stageOK N L d D h w p C := by
  have ht := trackedOK hn hs hv w p
  refine ⟨ht,?_⟩
  rw [Nat.succ_mul,pow_add]
  exact bankCap hs (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right L (Nat.le_add_right _ _))) hc ht
