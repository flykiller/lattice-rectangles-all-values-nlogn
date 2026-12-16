import FastLeafCacheWidth
import FastTransferAxes
namespace Rectangles.Analysis.Digits.Fast.TransferWidth
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open CyclicRow.Width (VectorFits RoundRaw powSmall vector rounding)
open Tensor (Cap)
open WidthProof (factor nodeWidth)
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ factor Direct.sources NodeEval.nodes
variable {N s b l r i m a d n q c t k j L D h u e f : ℕ} {w p : Bool} {C : ChildZ}
open Series (Fraction)
open Nodal (orders)
attribute [local irreducible] Transfer.line Catalogue.makeLine LeafBank.material

attribute [local irreducible] Parts.localZ Short.horizontal Short.vertical Level.slice
  Level.leaf Level.item Parts.decodeZ Fixed.fetchPair Fixed.fetch Parts.axisA Parts.axisB

theorem coordinates (hs : Bounds N L) (hx : s < grid N) (hl : l ≤ N.sqrt) :
    Fr (28*L) (Parts.coords N s l).1 ∧ Fr (28*L) (Parts.coords N s l).2 := by
  have hr := hs.room
  have hu : Scalar L (s:ℤ) := smallNat (hx.le.trans hs.grid)
  have hv : Scalar L (l:ℤ) := smallNat (hl.trans hs.roots)
  have ht := keyComponent hs ((hu.prod hv).up (by omega)) (u:=1) (Tensor.capOne.enlarge (by omega))
  have ht' := keyComponent hs ((hu.prod hv).up (by omega)) (u:=l) (hl.trans hs.roots)
  have hz := keyComponent hs (hu.up (by omega)) hs.width
  have hc : Scalar L 8192 :=
    CyclicRow.Width.Small.up (e:=13) (by unfold CyclicRow.Width.Small; decide) (by omega)
  have g (x : Fraction) (v : VecZ) (h : Fr (9*L) x) (h' : VectorFits (12*L) v) :
      Fr (28*L) (Parts.localZ N x v) := by
    rw [Parts.localZ]
    exact ((h.mul (intFr (hc.prod (power hs.radius 3)))).sub (dyadic (b:=1) h' (by omega))).up (f:=28*L) (by omega)
  have hh := axes hs hx hl
  simp only [Parts.coords,Short.key]
  exact ⟨g _ _ hh.1 ⟨ht.1,ht'.2⟩,g _ _ hh.2 hz⟩

theorem decoded (hn : 2^32 ≤ N) (hs : Bounds N L) (hl : l ≤ N.sqrt)
    (p : Bool) {z : VecZ × VecZ} (hz : VectorFits L z.1 ∧ VectorFits L z.2) :
    Fr (5*L) (Parts.decodeZ N l (keepBits N) p z) := by
  have hr := hs.room
  have hh := hs.leaf
  unfold signedBits magBits at hh
  have hk : keepBits N ≤ L := by omega
  have hi {x : ℕ} (h : Cap x L) : Fr L (Interp.rational x N.sqrt).out :=
    ⟨smallNat h,zero _,smallNat hs.roots,by
      change 0 < (N.sqrt:ℤ); exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < N)⟩
  have hx : Fr L (Interp.weight N p l).out := by
    rw [Interp.weight]
    split
    · exact hi (hl.trans hs.roots)
    · simpa only [Interp.rational,Nat.cast_one] using! intFr (one L)
  have hy : Fr L (if p then (Interp.rational 1 N.sqrt).out else Parts.integer 0) := by
    split
    · exact hi (Tensor.capOne.enlarge (by omega))
    · exact intFr (zero _)
  rw [Parts.decodeZ]
  exact ((hx.mul (dyadic hz.1 hk)).add (hy.mul (dyadic hz.2 hk))).up (f:=5*L) (by omega)

def mixCost (n L : ℕ) := (28*L+1)*n+n+2
def leafCost (n L : ℕ) := (((mixCost n L+5*L+1+1)*n+1)*n)

theorem blendSize {x y : Fraction} (hx : Fr (28*L) x) (hy : Fr (28*L) y)
    (hd : d < n) (hj : j < d+1) : Fr (mixCost n L) (Parts.blendZ x y d j) := by
  have h : Cap (d.choose j) n := by
    exact (Nat.choose_le_two_pow d j).trans (Nat.pow_le_pow_right (by decide) hd.le)
  have hh := ((hx.pow j).mul (hy.pow (d-j))).mul (intFr (smallNat h))
  apply hh.up
  rw [← mul_add,Nat.add_sub_of_le (by omega : j ≤ d)]
  unfold mixCost
  have := Nat.mul_le_mul_left (28*L+1) hd.le
  omega

def LeafInput (N L s e n : ℕ) (v : Slice) :=
  let l := floorBlock (Level.width N 2) e
  Fr (28*L) (Parts.coords N s l).1 ∧ Fr (28*L) (Parts.coords N s l).2 ∧
  ∀ d < n, ∀ j < d+1, ∀ p : Bool, Fr (5*L) (Parts.decodeZ N l (keepBits N) p (item v d j))

theorem leafSum {v : Slice} (h : LeafInput N L s e n v) (p : Bool) :
    Fr (leafCost n L) (Parts.leaf n N s e (keepBits N) p v) := by
  unfold Parts.leaf
  apply sumFr
  intro d hd
  refine (sumFr (e:=mixCost n L+5*L+1) (fun j hj => ?_)).up (Nat.mul_le_mul_left _ hd)
  exact (blendSize h.1 h.2.1 hd hj).mul (h.2.2 d hd j hj p)

theorem sliceData (hn : 2^32 ≤ N) (hs : Bounds N L) (hl : l ≤ N.sqrt)
    (ht : n ≤ leafM N) (s : ℕ) (w : Bool) (hd : d < orders) (hj : j < d+1) :
    let T := (Level.leaf N s l (LeafBank.material N w)).data
    let z := item (slice T n orders).data d j
    VectorFits L z.1 ∧ VectorFits L z.2 := by
  let T := Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N (Line.angle N s) l)
  have hc (p : Bool) := WidthProof.cacheFits hn ht hl w p (Line.angle N s) hd hj
  have ha : Fixed.fits (signedBits N) ((fetchPair T d j).1.getD n 0) := by
    simpa only [Bool.false_eq_true,ite_false] using hc false
  have hb : Fixed.fits (signedBits N) ((fetchPair T d j).2.getD n 0) := by
    simpa only [ite_true] using hc true
  rw [Level.leafEq]
  change VectorFits L (item (slice T n orders).data d j).1 ∧ VectorFits L (item (slice T n orders).data d j).2
  rw [itemEq T n hd hj]
  exact ⟨vector ha hs.leaf,vector hb hs.leaf⟩

theorem leafInput (hn : 2^32 ≤ N) (hs : Bounds N L) (hx : s < grid N) (he : e ≤ N.sqrt)
    (w : Bool) :
    let l := floorBlock (Level.width N 2) e
    let T := (Level.leaf N s l (LeafBank.material N w)).data
    LeafInput N L s e orders (slice T (e-l) orders).data := by
  intro l T
  have hl : l ≤ N.sqrt := (Nat.div_mul_le_self (e-1) (Level.width N 2)).trans (by omega)
  have ha := coordinates hs hx hl
  unfold LeafInput
  refine ⟨ha.1,ha.2,?_⟩
  intro d hd j hj p
  exact decoded hn hs hl p (sliceData hn hs hl (floorNear N e) s w hd hj)
