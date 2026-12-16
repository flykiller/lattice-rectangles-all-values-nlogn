import FastLeafSpec
import FastTransferLeaf
import FastTransferLayers
import FastTreeReadiness
import FastPreparedWidths
import FastInterpReady

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Level
open Nodal (orders)
open InterpWidth (digits tables standardState)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ
  Catalogue.makeLine Transfer.line LeafBank.material LeafPath.computedTree RadialNode.nodes
  RegData.sample CyclicRow.build Interp.prepare Regular.build Fields.build Radial.build
variable {N s L M l r : ℕ}

noncomputable def queryTree (w p : Bool) (N : ℕ) :=
  LeafPath.computedTree N (Direct.bits N) (RadialNode.nodes N) w p

noncomputable def queryRows (N : ℕ) := tables N (coeffBits N+7+1)

noncomputable def rotationDigits (N : ℕ) := digits N (coeffBits N+7+1)

noncomputable def queryEndsAt (N s l r : ℕ) (w p : Bool) :=
  let v := (sampleInterval N s Build.Q orders p (queryTree w p N) (queryRows N) l r).data
  let z := Interp.runWith orders id N s (rotationDigits N) (Words.rowBits N) (coeffBits N+7+1)
    p (Interp.prepare orders N (rotationDigits N)) v
  Single.applyBoth N s N.sqrt (coeffBits N+7) w p (Radial.points N) z

theorem actualModes : ModeData orders queryRows queryTree := by
  refine ⟨Nat.succ_pos _,fun _ ↦ rfl,?_,?_⟩
  · intro w p N
    unfold queryTree LeafPath.computedTree
    rfl
  · intro w p N _
    unfold queryTree LeafPath.computedTree
    exact directionBank N

theorem samplesMatch (N : ℕ) (w : Bool) :
    RegData.vector N w = nodeSamples orders N w := by
  funext i
  simp only [RegData.vector,Catalogue.orderEq,nodeSamples]

theorem actualFinish (N s l r : ℕ) (w p : Bool) :
    Direct.query (RadialNode.prepare N) s l r w p =
      finishValue matrixBits orders Build.Q N s l r (regularDigits orders N w (queryRows N))
        (fieldDigits orders Build.Q N w (queryTree w p N)) w p (queryEndsAt N s l r w p) := by
  rw [Direct.query,InterpWidth.stateEq]
  simp only [standardState,Radial.loadTables,Online.query,samplesMatch,finishValue,
    regularDigits,fieldDigits,Catalogue.widthEq,Catalogue.sampleWidthEq]
  rfl

theorem actualPoints (hn : 2^32 ≤ N) (h : ReaderRoom orders N L M) (s : ℕ) :
    termLimit M N s (Radial.points N) :=
  fun _ hi w p ↦ ((Radial.queryOK hn s hi).2.2 w p).up h.single

-- Extract exactly the layer arrays used in the radial variant of the program.
theorem actualLayers (w p : Bool)
    (ht : WithRadialTable.Rectangles.Analysis.Digits.Fast.TransferWidth.LayersOK N L w p) :
    layersFit L (Level.build Transfer.line (Direct.bits N) (coeffBits N+2) N w p
      (RadialNode.nodes N)) := by
  obtain ⟨_,_,_,hl,hm,hh,h1,h2,h3⟩ := ht
  rw [← Catalogue.makeLineEq]
  exact layersBuilt hl hm hh h1 h2 h3

theorem actualEnds (hn : 2^32 ≤ N) (hs : s < grid N) (hr : r ≤ N.sqrt)
    (hb : TransferWidth.Bounds N L) (hm : ReaderRoom orders N L M) (w p : Bool)
    (ht : WithRadialTable.Rectangles.Analysis.Digits.Fast.TransferWidth.LayersOK N L w p)
    (hz : InterpWidth.Checked L s l r (Direct.select (RadialNode.prepare N) w p)) :
    bothInputs M orders Build.Q N (queryEndsAt N s l r w p) := by
  have hp := prefixBuilt hn hm.chart hs w p (actualLayers w p ht)
  rw [InterpWidth.stateEq] at hz
  obtain ⟨_,_,_,_,_,hx,hy⟩ := hz
  exact checkedEndpoints (l:=l) (T:=queryRows N) hr rfl hb.room (by have := hb.prec; omega)
    hm.columns hm.far hm.box (hb.leaf.trans hm.leaf) hp (actualPoints hn hm s)
    w p (rotationDigits N) (Words.rowBits N) (coeffBits N+7+1)
    (Interp.prepare orders N (rotationDigits N)) id hx hy

end Rectangles.Analysis.Digits.Fast.RegularCount
