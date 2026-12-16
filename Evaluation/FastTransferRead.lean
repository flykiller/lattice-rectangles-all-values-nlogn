import FastTransferFraction
import FastTransferLayers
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

theorem farValue {T : BankZ} (hn : 2^32 ≤ N) (hs : Size N L) (hk : k ≤ L) (hb : BankOK (2^(10*L)) T)
    (hd : Bounded h T) (hh : h ≤ 3) (B : Box.Store) (H : Index) (s d D e q n : ℕ) :
    let a := (access N B H T s d D e).data
    let x := (emitPart q n (Level.reduce N s a).data).data
    Fr (192*L) (Parts.far N k x) := by
  have hr := hs.room
  rw [access]
  split
  · exact intFr (zero _)
  · let i := Transfer.cell N s (localSize N d)
    let v := (T.getD (e/d) #[]).getD i []
    have hv : v.length ≤ 3 := (hd _ _).1.trans hh
    have hc : Cap v.length L := hv.trans ((show 3 ≤ 2^2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega)))
    have hu := combined hn hs s (hb (e/d) i)
    have ht : VectorFits (192*L) (Level.combine N s v).data := by
      apply hu.bits
      exact ((show Cap (2^(191*L)) (191*L) from le_rfl).times hc).enlarge (by omega)
    have hg : Short.modulus N = (denominator N:ℤ) := by simp [Short.modulus,denominator]
    have hm := modulus hn hs
    rw [hg] at hm
    change Fr _ (Transfer.ratio k ((denominator N)^94) (Level.combine N s v).data)
    refine ⟨ht.1,ht.2,?_,?_⟩
    · simp only [Transfer.ratio,Nat.cast_pow]
      exact ((powSmall k).prod (power hm 94)).up (by omega)
    · simp only [Transfer.ratio,denominator]; positivity
