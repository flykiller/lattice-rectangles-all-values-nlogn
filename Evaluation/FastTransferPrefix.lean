import FastTransferLeaf
import FastTransferRead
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

attribute [local irreducible] Level.build Level.slice Level.access Level.leaf Level.reduce
  Level.emitPart Parts.far Parts.leaf levelsAt

def BundleOK (N L s e n k b : ℕ) (p : Bool) : Option Bundle → Prop
  | none => True
  | some z =>
    Fr (192*L) (Parts.far N k z.high) ∧ Fr (192*L) (Parts.far N k z.mid) ∧
    Fr (192*L) (Parts.far N k z.low) ∧ LeafInput N L s e n z.tail ∧
    Fr (leafCost n L) (Parts.leaf n N s e b p z.tail)

def route (N s e q n : ℕ) (z : Option Pieces) :=
  (emit q n (narrow N e n (Level.finish N s z).data).data).data

theorem upBank {T : BankZ} (h : BankOK b T) (hb : b ≤ c) : BankOK c T :=
  fun i j => (h i j).up hb

theorem prefixOK (hn : 2^32 ≤ N) (hs : Bounds N L) (hx : s < grid N) (he : e ≤ N.sqrt)
    (w p : Bool) (q : ℕ) (a : PreparedZ) (hL : a.layers = levelsAt N w p)
    (hT : a.tails = LeafBank.material N w) :
    BundleOK N L s e orders (coeffBits N+2) (keepBits N) p
      (route N s e q orders (readPrefix N s a e).data) := by
  obtain ⟨_,_,_,hl,hm,hh,h1,h2,h3⟩ := layers hn hs.toSize w p
  have ha := farValue hn hs.toSize hs.scale hh h3 le_rfl a.boxes a.plans.high s
    (Level.width N 4) 0 (floorBlock (Level.width N 4) e) q orders
  have hb := farValue hn hs.toSize hs.scale
    (upBank hm (Nat.pow_le_pow_right (by decide) (by omega))) h2 (by decide)
    a.boxes a.plans.mid s (Level.width N 3) (Level.width N 4) (floorBlock (Level.width N 3) e) q orders
  have hc := farValue hn hs.toSize hs.scale
    (upBank hl (Nat.pow_le_pow_right (by decide) (by omega))) h1 (by decide)
    a.boxes a.plans.low s (Level.width N 2) (Level.width N 3) (floorBlock (Level.width N 2) e) q orders
  have hd := leafInput hn hs hx he w
  rw [readPrefix]
  split
  · exact True.intro
  · rw [hL,hT]
    exact ⟨ha,hb,hc,hd,leafSum hd p⟩

theorem interval (hn : 2^32 ≤ N) (hs : Bounds N L) (hx : s < grid N) (hr : r ≤ N.sqrt)
    (w p : Bool) (l q : ℕ) (a : PreparedZ) (hL : a.layers = levelsAt N w p)
    (hT : a.tails = LeafBank.material N w) :
    let v := (readInterval N s q orders a l r).data
    BundleOK N L s r orders (coeffBits N+2) (keepBits N) p v.1 ∧
    BundleOK N L s (l-1) orders (coeffBits N+2) (keepBits N) p v.2 := by
  simp only [readInterval,withLeaves,extractRange]
  rw [Level.query]
  split
  · exact ⟨prefixOK hn hs hx hr w p q a hL hT,prefixOK hn hs hx (by omega) w p q a hL hT⟩
  · exact ⟨True.intro,True.intro⟩
