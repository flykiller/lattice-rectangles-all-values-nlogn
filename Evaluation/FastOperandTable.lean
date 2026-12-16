import FastOperand
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

open Tensor (Cap)
open CyclicRow.Width (radiusCap)
attribute [local irreducible] LeafBank.material LeafBank.values LeafBank.stored RegData.vector
def margin (N : ℕ) := 8220 + 4*precision N

theorem leafSize {u : LeafKey} (hn : 2^32 ≤ N) (hu : u ∈ leafKeys N)
    (hi : i ≤ leafM N) (a : Fin orders) (w : Bool) :
    Cap (LeafBank.kernel orders N w u i a.val).bound (margin N) := by
  have he := expSize (leafDepth hn hu hi a)
  have hc : Cap 1536 11 := by unfold Cap; decide
  have hr := radiusCap N
  have hq : Cap (1536*Short.radius N^2) (11+(precision N+precision N)) := by
    rw [sq]; exact hc.times (hr.times hr)
  have hz := (he.times he).times hq
  cases w
  · exact hz.enlarge (by unfold margin; omega)
  · exact (hz.times hq).enlarge (by unfold margin; omega)

theorem regSize (N : ℕ) (i : Fin orders) (w : Bool) :
    Cap (RegData.remainder orders N w i.val).bound (margin N) := by
  have he := expSize (regDepth N i)
  have hd : Cap (RegData.denom N) (4+precision N) :=
    (show Cap 16 4 by unfold Cap; decide).times (radiusCap N)
  have hq := Tensor.capTwo.times hd
  cases w
  · exact ((he.times hq).plus hd).enlarge (by unfold margin; omega)
  · exact (((he.times hq).times hq).plus (hd.times hd)).enlarge (by unfold margin; omega)

def roundSize (N b : ℕ) := 2*b + 16 + margin N + 3
def probeFits (N b : ℕ) (u : Code) :=
  Cap u.bound (margin N) ∧
  Fixed.fits (roundSize N b) (u.eval (b+(b+16))) ∧
  Fixed.fits (roundSize N b) (LeafBank.probe b (b+16) u).1

theorem probe {u : Code} {z : ℂ} (h : Good u z) (hc : Cap u.bound (margin N)) (b : ℕ) :
    probeFits N b u := by
  refine ⟨hc,?_,?_⟩
  · exact (CyclicRow.Width.outOf (B:=b+(b+16)) (w:=2*b+16+margin N) h hc (by omega)).2.2
  · apply ZTransform.signedCap (B:=b) (c:=margin N+1) _ (by unfold roundSize; omega)
    have hh := triangle (LeafBank.probeBound h b (show 2 ≤ b+16 by omega)) h.bounded
    have hu : u.bound+1 ≤ 2^(margin N+1) := (hc.plus Tensor.capOne).enlarge (by omega)
    refine hh.trans ((add_le_add (stepSmall _) le_rfl).trans ?_)
    rw [add_comm]
    exact_mod_cast hu

theorem leafProbe {u : LeafKey} (hn : 2^32 ≤ N) (hu : u ∈ leafKeys N)
    (hi : i ≤ leafM N) (a : Fin orders) (w : Bool) (hf : ¬poleDigit N u i) :
    probeFits N (inputBits N) (LeafBank.kernel orders N w u i a.val) :=
  probe (LeafBank.kernelGood N u w i hf a) (leafSize hn hu hi a w) _

theorem regProbe (N : ℕ) (i : Fin orders) (w : Bool) :
    probeFits N (Regular.sampleBits N) (RegData.remainder orders N w i.val) ∧
    Fixed.fits (roundSize N (Regular.sampleBits N)) (RegData.vector N w i) := by
  have hh := probe (RegData.remainderGood N w i) (regSize N i w) (Regular.sampleBits N)
  refine ⟨hh,?_⟩
  simp only [RegData.vector,RegData.sample,Catalogue.orderEq,Catalogue.sampleWidthEq]
  exact hh.2.2

open Build
attribute [local irreducible] Direct.sources Catalogue.bank Direction.table Direction.computed Box.model
theorem pageData (N : ℕ) (z : Shape) :
    (Box.page (Direct.sources N).boxes z).pages = (Box.page (Box.model N) z).pages := by
  have he : (Direct.sources N).boxes = Direction.store N Direction.table := by
    simp only [Direct.sources,Catalogue.bitsEq,Direction.computedEq]
    rw [show 6*(Nodal.stepsFor matrixBits+1) = Q from rfl,Catalogue.widthEq]
    rfl
  rw [he,← Catalogue.bankEq]
  change _ = (Box.page (Direction.store N Box.angles) z).pages
  rcases Direction.pageCases N z with h|⟨h1,h2⟩
  · rw [h]
  · rw [h1,h2]

theorem boxStored {z : Build.Shape} (hz : z ∈ shapeCodes N) {key : Key}
    (hk : key ∈ keysZ N globalCap) {t : OrderCode} (ht : t ∈ orderCodes (2^z.1) (2^z.2))
    (f : Words.FieldNo) (v : VecZ) :
    let b := Box.fetch (2^z.1) (Box.getKeys N (Box.page (Direct.sources N).boxes z).pages key) t
    v ∈ b.sums.getD f.val #[] → Fixed.fits (Words.boxSigned N) v := by
  rw [pageData,Box.pageEq hz]
  dsimp only
  rw [Box.getKeysEq _ hk,Box.fetchEq _ ht,Box.rawBlock]
  dsimp only
  rw [tabGet _ _ f.isLt]
  simp only [List.mem_toArray,(sortSpec _ _).1]
  exact Words.boxFits hz hk t f v
