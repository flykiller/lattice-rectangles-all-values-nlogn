import FastTransferFraction
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}
open Series (Fraction)
open Nodal (orders)
attribute [local irreducible] Transfer.line Catalogue.makeLine LeafBank.material

structure Bounds (N L : ℕ)  : Prop extends Size N L where
  leaf : signedBits N ≤ L
  grid : Cap (grid N) L
  roots : Cap N.sqrt L
  width : Cap (Short.width N) L
  radius : Scalar L (Short.radius N:ℤ)

theorem bounds (hn : 2^32 ≤ N) (M : ℕ) (hM : mat Transfer.line ≤ 2^M) :
    Bounds N (slope M*precision N) := by
  have hs := size hn M hM
  have hh := hs.prec
  have hl := (WidthProof.sizes hn).leaf
  have ht : signedBits N ≤ slope M*precision N := by
    unfold slope; rw [add_mul,add_mul]; omega
  refine ⟨hs,ht,?_,?_,?_,?_⟩
  · have hg : grid N ≤ 4*N := (gridBounds N (by omega)).2.1
    exact hg.trans ((Tensor.capFour.times (show Cap N (precision N) from precisionBound N)).enlarge (by omega))
  · exact (Nat.sqrt_le_self N).trans ((precisionBound N).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  · change leafM N ≤ 2^_
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp
    unfold signedBits magBits at ht
    omega
  · exact smallNat ((CyclicRow.Width.radiusCap N).enlarge (by omega))

theorem Bounds.den (hs : Bounds N L) : Scalar L (denominator N:ℤ) := smallNat hs.grid
theorem positive (N : ℕ) : 0 < (denominator N:ℤ) := by unfold denominator; positivity

theorem rateOK (hs : Bounds N L) (hx : s < grid N) : Fr (3*L) (Parts.rate N s) := by
  have hr := hs.room
  have hn : Scalar L (s:ℤ) := smallNat (hx.le.trans hs.grid)
  have hc : Scalar L (precision N:ℤ) :=
    smallNat (show Cap (precision N) L from (by have := hs.prec; exact (show precision N ≤ L by omega).trans Nat.lt_two_pow_self.le))
  have h9 : Scalar L 9 := CyclicRow.Width.Small.up (e:=4) (by unfold CyclicRow.Width.Small; decide) (by omega)
  have h2 : Scalar L 2 := (powSmall 1).up (by omega)
  have h69 : Scalar (L+L) 69 := CyclicRow.Width.Small.up (e:=7) (by unfold CyclicRow.Width.Small; decide) (by omega)
  exact ⟨(h9.prod hn).up (by omega),((h2.prod hc).sum h69).up (by omega),
    (h9.prod hs.den).up (by omega),by change 0 < 9*(denominator N:ℤ); have := positive N; positivity⟩

theorem axes (hs : Bounds N L) (hx : s < grid N) (hl : l ≤ N.sqrt) :
    Fr (9*L) (Parts.axisA N s l) ∧ Fr (9*L) (Parts.axisB N s) := by
  have hr := hs.room
  have hu : Scalar L (s:ℤ) := smallNat (hx.le.trans hs.grid)
  have hv : Scalar L (l:ℤ) := smallNat (hl.trans hs.roots)
  have hw := smallNat hs.width
  have ha := rounding (hu.prod hv) (hs.den.up (by omega)) (positive N) (w:=3*L) (by omega)
  have hb := rounding hu hs.den (positive N) (w:=3*L) (by omega)
  have ht := rateOK hs hx
  exact ⟨(((ht.mul (intFr hv)).sub (intFr ha.output)).up (by omega)),
    (((ht.sub (intFr hb.output)).mul (intFr hw)).up (by omega))⟩

theorem keyComponent (hs : Bounds N L) {x : ℤ} (hx : Scalar (2*L) x)
    (hu : Cap u L) : VectorFits (12*L)
      (Short.horizontal N x (denominator N) u,Short.vertical N u) := by
  have hr := hs.room
  have hp := hs.prec
  have hc : Scalar L (precision N:ℤ) :=
    smallNat ((show precision N ≤ L by omega).trans Nat.lt_two_pow_self.le)
  have hcst : Scalar L 16384 :=
    CyclicRow.Width.Small.up (e:=14) (by unfold CyclicRow.Width.Small; decide) (by omega)
  have h9 : Scalar L 9 := CyclicRow.Width.Small.up (e:=4) (by unfold CyclicRow.Width.Small; decide) (by omega)
  have h2 : Scalar L 2 := (powSmall 1).up (by omega)
  have h69 : Scalar (L+L) 69 := CyclicRow.Width.Small.up (e:=7) (by unfold CyclicRow.Width.Small; decide) (by omega)
  have hx' := ((rounding hx (hs.den.up (by omega)) (positive N) (w:=3*L) (by omega)).output.prod hs.den)
  have hy := ((hx.up (show 2*L ≤ 3*L+L by omega)).diff hx')
  have hz := ((hy.prod (smallNat hu)).prod hcst).prod (power hs.radius 3)
  have ht := ((((h2.prod hc).sum h69).prod (smallNat hu)).prod hcst).prod (power hs.radius 3)
  have hg : Short.modulus N = (denominator N:ℤ) := by simp [Short.modulus,denominator]
  rw [Short.horizontal,Short.vertical,hg]
  exact ⟨(rounding hz (hs.den.up (by omega)) (positive N) (by omega)).output,
    (rounding ht ((h9.prod hs.den).up (by omega)) (by have := positive N; positivity) (by omega)).output⟩
