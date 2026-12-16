import FastInterpPrecision
namespace Rectangles.Analysis.Digits.Fast.InterpWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits powSmall)
open Tensor (Cap)
open TransferWidth
open Series (Fraction)
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources LeafBank.material RegData.vector
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool}
open Tensor (capOne capTwo capFour)
open Online
variable {z : Row}
attribute [local irreducible] CyclicRow.build tables digits

theorem fromAbs {x : ℤ} (h : Cap x.natAbs L) : Scalar L x := by
  rw [Scalar,CyclicRow.Width.Small,← Int.natCast_natAbs]
  exact_mod_cast h

theorem fromMag {v : VecZ} (h : Cap (mag v) L) : VectorFits L v :=
  ⟨fromAbs (left h),fromAbs (right h)⟩

theorem phase (h : Data N L) (hs : s < grid N) {x : ℤ}
    (hi : i ≤ N.sqrt) (hu : x.natAbs ≤ tagCap N+tagCap N) :
    VectorFits (12*L) (Series.rawPhase N s (denominator N) i x) := by
  have hl := h.room
  have hp : Cap (Nat.clog 2 (N+2)) L :=
    (show Cap (precision N) (precision N) from Nat.lt_two_pow_self.le).enlarge (by have := h.prec; omega)
  have hc := (capTwo.times hp).plus (show Cap 69 7 by unfold Cap; decide)
  have hv := (h.mesh.times h.root).plus ((h.angle.plus h.angle).times h.den)
  exact fromMag ((Online.phaseBound hs hi hu).trans
    ((((h.root.times hc).times h.den).plus ((hv.times (show Cap 9 4 by unfold Cap; decide)).times
      (show Cap (Short.modulus N).natAbs L by
        rw [show Short.modulus N = (denominator N:ℤ) by simp [Short.modulus,denominator],Int.natAbs_natCast]; exact h.den))).enlarge (by omega)))

theorem quotient {v y : VecZ} (hv : VectorFits L v) (hy : VectorFits L y)
    (hp : 0 < (Series.ratioZ v y).den) : Fr (L+L+1) (Series.ratioZ v y) := by
  refine ⟨(hv.1.prod hy.1).sum (hv.2.prod hy.2),(hv.2.prod hy.1).diff (hv.1.prod hy.2),?_,hp⟩
  simp only [Series.ratioZ,sq]
  exact (hy.1.prod hy.1).sum (hy.2.prod hy.2)

theorem position (h : Data N L) (hs : s < grid N) (hz : GoodRow N z) (hu : 0 < z.step) :
    let f := Series.ratio N s (denominator N) z
    let i := Series.closest f z.last
    let v := (Series.request N s (denominator N) z).offset
    Fr (25*L) f ∧ CyclicRow.Width.RoundRaw (26*L) (-f.re) f.den ∧
    i ≤ N.sqrt ∧ Fr (27*L) v := by
  intro f i v
  obtain ⟨ha,hb,hc,hd,he⟩ := hz
  have hl := h.room
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hx : Fr (25*L) f :=
    (quotient (phase h hs ha (hd.trans (Nat.le_add_right _ _))) (phase h hs hb he)
      (Series.positive N s hm z hu)).up (by omega)
  have hi : i ≤ N.sqrt := (min_le_left ..).trans hc
  have hk := hx.den.prod (smallNat (show Cap i L from hi.trans h.root))
  refine ⟨hx,CyclicRow.Width.rounding hx.neg.re hx.den hx.pos (by omega),hi,?_⟩
  exact ⟨(((hx.re.up (by omega)).sum hk).up (by omega)),hx.im.up (by omega),
    hx.den.up (by omega),hx.pos⟩

theorem reciprocal (h : Data N L) (hs : s < grid N) (hz : GoodRow N z) (hu : 0 < z.step)
    (hd : d = 1 ∨ d = 2) (ha : a ≤ 61*L) (side : Bool) :
    Fr (122*L) (Interp.inverseStep N s d a (Center.prepare N (denominator N) a) z side).out := by
  let v := Series.rawPhase N s (denominator N) z.step z.delta
  let y := if side then (-v.1,-v.2) else v
  have hl := h.room
  have hv : VectorFits (12*L) v := phase h hs hz.2.1 hz.2.2.2.2
  have hy : VectorFits (12*L) y := by
    unfold y; split
    · simpa only [VectorFits,CyclicRow.Width.Small,abs_neg] using hv
    · exact hv
  have hc : VectorFits (25*L) (Center.component y d) := by
    rw [Center.component]
    split
    · exact widen hy (by omega)
    · exact widen (cmul hy hy) (by omega)
  have hm : 0 < denominator N := by unfold denominator; positivity
  have hn : Series.asC y ≠ 0 := by
    intro eq
    have hh := congrArg Complex.re eq
    have hh' : y.1 = 0 := by simpa [Series.asC] using hh
    have hx : v.1 ≠ 0 := by simp only [v,Series.rawPhase]; exact neg_ne_zero.mpr (by positivity)
    unfold y at hh'; split at hh' <;> simp [hx] at hh'
  have hg : Series.asC (Center.component y d) ≠ 0 := by
    rw [Center.componentEq y hd]; exact pow_ne_zero _ hn
  have hpos : 0 < (Series.ratioZ (1,0) (Center.component y d)).den := by
    generalize Center.component y d = u at hg ⊢
    rw [Series.ratioZ]
    dsimp only
    by_cases hr : u.1 = 0
    · have hq : u.2 ≠ 0 := by
        intro hi; exact hg (by apply Complex.ext <;> simp [Series.asC,hr,hi])
      positivity
    · positivity
  have hr := quotient (L:=25*L) (v:=(1,0)) ⟨one _,zero _⟩ hc hpos
  have hw := dyadic (b:=a+2) (seeds h hd a) (by omega)
  exact (hw.mul hr).up (by omega)
