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

attribute [local irreducible] Catalogue.makeLine Transfer.line

def Rounded (L k : ℕ) (z : Series.Fraction) :=
  Scalar (5*L) z.re ∧ Scalar (5*L) z.im ∧ 0 < z.den ∧ Scalar (2*L) z.den ∧
  Scalar (13*L) ((z.re^2+z.im^2)*(2^k:ℤ)^2) ∧ Scalar (4*L) ((z.den:ℤ)^2) ∧
  RoundRaw (7*L) (z.re*2^k) z.den ∧ RoundRaw (7*L) (z.im*2^k) z.den ∧
  VectorFits (7*L) (roundAt k z)

theorem roundOK {z : Series.Fraction} (hl : 32 ≤ L) (hk : k ≤ L)
    (hx : Scalar (5*L) z.re) (hy : Scalar (5*L) z.im) (hd : 0 < z.den)
    (hc : Scalar (2*L) z.den) : Rounded L k z := by
  have hh := hc
  have ha (x : ℤ) (h : Scalar (5*L) x) : RoundRaw (7*L) (x*2^k) z.den :=
    rounding (h.prod (powSmall k)) (hh.up (by omega)) (by positivity) (by omega)
  have he := ha _ hx
  have hf := ha _ hy
  refine ⟨hx,hy,hd,hc,?_,?_,he,hf,?_⟩
  · rw [pow_two,pow_two,pow_two]
    exact (((hx.prod hx).sum (hy.prod hy)).prod ((powSmall k).prod (powSmall k))).up (by omega)
  · rw [sq]; exact (hh.prod hh).up (by omega)
  · rw [roundAt]
    split
    · exact (zeroV (2^(7*L))).bits le_rfl
    · exact ⟨he.output,hf.output⟩

def MatrixOK (N L : ℕ) (v : NodesZ) :=
  ∀ j : I,
    let g := Catalogue.makeLine Catalogue.columns j.val
    let x := fun i : I => scaled (v i) (g.num i)
    (∀ i, VectorFits (4*L) (x i)) ∧
    (∀ S : Finset I, VectorFits (5*L) (∑ i ∈ S, x i)) ∧
    Rounded L (coeffBits N+2) (Transfer.ratio (Direct.bits N) g.den (Transfer.dot g v)) ∧
    VectorFits (7*L) (Transfer.compute (Catalogue.makeLine Catalogue.columns) (Direct.bits N)
      (coeffBits N+2) v j.val)

theorem mix (hs : Size N L) {v : NodesZ} (hv : ∀ i, VectorFits (3*L) (v i)) :
    MatrixOK N L v := by
  unfold MatrixOK
  intro j g x
  have hr := hs.room
  have he : g = Transfer.line j.val := by unfold g; rw [Catalogue.makeLineEq]
  have hg : 0 < g.den ∧ Cap g.den L ∧ ∀ i : I, Scalar L (g.num i) :=
    by rw [he]; exact matrixSize hs j
  have hx (i : I) : VectorFits (4*L) (x i) :=
    widen (scale (hv i) (hg.2.2 i)) (by omega)
  have hu (S : Finset I) : VectorFits (5*L) (∑ i ∈ S, x i) := by
    have hc : Cap S.card L := by
      have hh := card_le_univ S
      rw [Fintype.card_fin] at hh
      exact hh.trans ((show 94 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact widen (vectorSum S x hx hc) (by omega)
  have hd : VectorFits (5*L) (Transfer.dot g v) := by
    rw [Transfer.dot,Fin.sum_ofFn]; exact hu univ
  have hb : Cap (2^Direct.bits N) L := Nat.pow_le_pow_right (by decide) hs.bits
  have hf := (hb.times hg.2.1).enlarge (show L+L ≤ 2*L by omega)
  have hpos : 0 < (2:ℤ)^Direct.bits N*(g.den:ℤ) := by have := hg.1; positivity
  have hfit : Scalar (2*L) ((2:ℤ)^Direct.bits N*(g.den:ℤ)) := by
    rw [Scalar,CyclicRow.Width.Small,abs_of_pos hpos]
    unfold Cap at hf
    exact_mod_cast hf
  have ht := roundOK (z:=Transfer.ratio (Direct.bits N) g.den (Transfer.dot g v))
    hr hs.scale hd.1 hd.2 hpos hfit
  exact ⟨hx,hu,ht,ht.2.2.2.2.2.2.2.2⟩
