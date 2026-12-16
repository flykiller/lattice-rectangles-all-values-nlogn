import FastTransferBound
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}

def Visits (N d D : ℕ) (C : ChildZ) :=
  0 < d ∧ d ≤ (balanced N).top ∧ d ∣ D ∧ Line.spans N d D (localScale N d) ∧
  Nodal.feeds N d (localScale N d) (view 0 C)

def samples (N d t a r : ℕ) (w p : Bool) (C : ChildZ) (i : I) (j : Fin (Transfer.count N d C)) :=
  NodeEval.nodes N t (localSize N d) w p (Transfer.source N a r C j.val) i

def changeAt (N d D j t : ℕ) (w p : Bool) (C : ChildZ) :=
  Transfer.delta N (NodeEval.nodes N) d t (localSize N d) (j*d/D*D) (j*d) ((j+1)*d) w p C

def DeltaOK (N L d D j t : ℕ) (w p : Bool) (C : ChildZ) :=
  let a := j*d
  let r := (j+1)*d
  let l := a/D*D
  let m := localSize N d
  ∀ i : I,
    (∀ S : Finset (Fin (Transfer.count N d C)),
      VectorFits (2*L) (∑ z ∈ S, samples N d t a r w p C i z)) ∧
    VectorFits (L+1) (NodeEval.nodes N t m w p (.focused m l r) i -
      NodeEval.nodes N t m w p (.focused m l a) i) ∧
    VectorFits (3*L) (changeAt N d D j t w p C i)

theorem changes (hn : 2^32 ≤ N) (hs : Size N L) (hv : Visits N d D C)
    (hj : j < N.sqrt/d) (t : ℕ) (w p : Bool) : DeltaOK N L d D j t w p C := by
  obtain ⟨hd,ht,hv,hw,hf⟩ := hv
  unfold DeltaOK
  intro a r l m i
  have hr : r ≤ N.sqrt := (Nat.mul_le_mul_right _ (show j+1 ≤ N.sqrt/d from hj)).trans
    (Nat.div_mul_le_self ..)
  have he : a+d = r := (Nat.succ_mul ..).symm
  have hg := hw ((j+1)*d) hr (dvd_mul_left ..)
  rw [← parent hd hv,fullStart hd he (dvd_mul_left ..)] at hg
  change r-l ≤ 2*Line.rad N*m at hg
  have hm : 0 < m := hd.trans_le (le_max_right _ _)
  have hl : l ≤ a := Nat.div_mul_le_self .. 
  have hk : baseScale N ≤ m := le_max_left _ _
  have hc : m ≤ ceilingScale N := scaleCap hn ht
  have hnode (q : Line.Job) (hq : Nodal.valid N m q) :
      VectorFits L (NodeEval.nodes N t m w p q i) :=
    vector (WidthProof.nodeStored hn hm hq t w p i) hs.node
  have ha := hnode (.focused m l a) ⟨hk,hc,dvd_refl _,hl,by omega,by omega⟩
  have hb := hnode (.focused m l r) ⟨hk,hc,dvd_refl _,by omega,hr,hg⟩
  have hz : VectorFits (L+1) (NodeEval.nodes N t m w p (.focused m l r) i -
      NodeEval.nodes N t m w p (.focused m l a) i) := ⟨hb.1.diff ha.1,hb.2.diff ha.2⟩
  have hcount : Transfer.count N d C ≤ N := by
    have hu := Nat.sqrt_le_self N
    have hx : d ≤ N := by omega
    cases C with
    | none => exact (Nat.div_le_self _ _).trans hx
    | some v => change 1 ≤ N; omega
  have hjob (z : Fin (Transfer.count N d C)) :
      VectorFits L (samples N d t a r w p C i z) := by
    unfold samples
    apply hnode
    have eq1 : Transfer.count N d C = jobCount N d (view 0 C) := by cases C <;> rfl
    have eq2 : Transfer.source N a r C = jobAt N a r (view 0 C) := by cases C <;> rfl
    rw [eq2]
    exact hf a r he hr _ (by rw [← eq1]; exact z.isLt)
  have hsum (S : Finset (Fin (Transfer.count N d C))) :
      VectorFits (2*L) (∑ z ∈ S, samples N d t a r w p C i z) := by
    rw [two_mul]
    apply vectorSum S _ hjob
    have hh := hs.prec
    exact (card_le_univ S).trans (by rw [Fintype.card_fin]; exact hcount.trans ((precisionBound N).trans (Nat.pow_le_pow_right (by decide) (by omega))))
  refine ⟨hsum,hz,?_⟩
  have ht' := hsum univ
  have hr' := widen hz (show L+1 ≤ 2*L by have := hs.room; omega)
  simp only [changeAt,Transfer.delta,Fin.sum_ofFn]
  exact widen (e:=2*L+1) ⟨ht'.1.diff hr'.1,ht'.2.diff hr'.2⟩ (by have := hs.room; omega)
