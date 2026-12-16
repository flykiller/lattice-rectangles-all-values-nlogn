import FastSignedRound
namespace Rectangles.Analysis.Digits.Fast.WidthProof
open Line Line.Fixed Safe Far Level Transfer Finset _root_.Rectangles.Analysis.Tree
open Nodal (orders)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable {N s b l r i m a d n q c t k j : ℕ} {w p : Bool}
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ

open CyclicRow.Ram.Tape.Gen (Sim Bounds)
open Build
attribute [local irreducible] NodeEval.nodes RegData.vector LeafBank.material LeafBank.values
  Direct.sources factor
structure Storage (N W : ℕ) : Prop where
  widths : Sizes N (factor*precision N)
  source : ∀ u ∈ leafKeys N, ∀ i ≤ leafM N, ¬poleDigit N u i → ∀ (a : Fin orders) (w : Bool),
    let f := LeafBank.kernel orders N w u i a.val
    probeFits N (inputBits N) f ∧ MachineRound N W (inputBits N) f ∧
    Fixed.fits W (LeafBank.values N w u i a.val)
  regular : ∀ (i : Fin orders) (w : Bool),
    let f := RegData.remainder orders N w i.val
    probeFits N (Regular.sampleBits N) f ∧ MachineRound N W (Regular.sampleBits N) f ∧
    Fixed.fits W (RegData.vector N w i)
  phase : ∀ d (a : Fin orders),
    Fixed.fits W (LeafBank.readPhase orders (LeafBank.phases orders (phaseBits N)) d a)
  leaf : ∀ n ≤ leafM N, ∀ l ≤ N.sqrt, ∀ (w p : Bool) (x : ℝ), ∀ d < orders, ∀ j < d+1,
    let pair := fetchPair (Fixed.fetch N (LeafBank.material N w) (Nodal.leafKey N x l)) d j
    Fixed.fits W ((if p then pair.2 else pair.1).getD n 0)
  row : ∀ a ≤ precision N, ∀ i ≤ 514*Short.radius N, ∀ j ≤ 514*Short.radius N,
    ∀ k ≤ N.sqrt, ∀ d, d = 1 ∨ d = 2 → ∀ (p : Bool) (s : Fin (Nodal.stepsFor (Catalogue.bitsQ Catalogue.columns)+1)),
    let T := CyclicRow.build N d
    let V := Series.fetch (if p then T.weighted else T.plain) ⟨a,i,j,k⟩
    Fixed.fits W (V (Fin.cast Catalogue.orderEq s))
  box : ∀ z ∈ shapeCodes N, ∀ key ∈ keysZ N globalCap, ∀ t ∈ orderCodes (2^z.1) (2^z.2),
    ∀ (f : Words.FieldNo) (v : VecZ),
    let b := Box.fetch (2^z.1) (Box.getKeys N (Box.page (Direct.sources N).boxes z).pages key) t
    v ∈ b.sums.getD f.val #[] → Fixed.fits W v
  node : ∀ m, 0 < m → ∀ q, Nodal.valid N m q → ∀ t w p j,
    Fixed.fits W (NodeEval.nodes N t m w p q j)

theorem storage {W : ℕ} (hn : 2^32 ≤ N) (hw : factor*precision N+4 ≤ W) : Storage N W := by
  have hs := sizes hn
  have hL : factor*precision N ≤ W := by omega
  constructor
  · exact hs
  · intro u hu i hi hf a w
    have hh := leafProbe hn hu hi a w hf
    exact ⟨hh,machineRound hn hs hw hs.source hh,enlarge (inputFits hn u w hf a) (hs.phase.trans hL)⟩
  · intro i w
    have hh := regProbe N i w
    exact ⟨hh.1,machineRound hn hs hw hs.sample hh.1,enlarge hh.2 (hs.sample.trans hL)⟩
  · exact fun d a => enlarge (phaseFits N d a) (hs.phase.trans hL)
  · intro n hn' l hl w p x d hd j hj
    exact enlarge (cacheFits hn hn' hl w p x hd hj) (hs.leaf.trans hL)
  · intro a ha i hi j hj k hk d hd p s
    rw [CyclicRow.build]
    exact enlarge (CyclicRow.Width.stored Catalogue.orderEq ha hi hj hk hd p s) (hs.row.trans hL)
  · intro z hz key hk t ht f v b hv
    exact enlarge (boxStored hz hk ht f v hv) (hs.box.trans hL)
  · intro m hm q hv t w p j
    exact enlarge (nodeStored hn hm hv t w p j) (hs.node.trans hL)

open CyclicRow.Ram (Performs PerformsProduct projectRuns productRuns)
open CyclicRow.Width (RoundRaw)

def Arithmetic (N W L : ℕ) :=
  LeafArithmetic L N ∧ 2*span L+2 ≤ W ∧
  (∀ x y : ℤ, CyclicRow.Width.Small (span L) x → CyclicRow.Width.Small (span L) y →
    PerformsProduct N W x y) ∧
  (∀ x y : ℤ, RoundRaw (span L) x y → Performs N W (span L) x y)

theorem arithmetic {W L : ℕ} (hn : 2^32 ≤ N) (hs : Sizes N L)
    (hw : 2*span L+2 ≤ W) : Arithmetic N W L := by
  have hh : precision N ≤ W := by have := hs.prec; unfold span at hw; omega
  have he : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hx : N < 2^W := Nat.lt_of_lt_of_le (by omega : N < 2^precision N)
    (Nat.pow_le_pow_right (by decide) hh)
  exact ⟨leafArithmetic hn hs,hw,fun _ _ h g => productRuns hn hx (h.prod g) (by omega),
    fun _ _ h => projectRuns hn hx h hw⟩

theorem spanLinear {L P : ℕ} (hp : 0 < P) : span (L*P) ≤ span L*P := by
  have hc := Nat.le_mul_of_pos_right (orders+3) hp
  unfold span
  nlinarith only [hc]

theorem uniform :
    ∃ code A B C, 0 < A ∧ Sim orders code A B C ∧
      ∀ N, 2^32 ≤ N → Bounds orders N C ∧ Storage N (A*precision N) ∧
        Arithmetic N (A*precision N) (factor*precision N) := by
  obtain ⟨code,A,B,C,hA,hp,hb⟩ := CyclicRow.Ram.Tape.Gen.allChecks (n:=orders) rfl
    (2*span factor+factor+4)
  refine ⟨code,A,B,C,lt_of_le_of_lt (Nat.zero_le _) hA,hp,fun N hn => ?_⟩
  have ht : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc := Nat.mul_le_mul_right (precision N) hA.le
  rw [add_mul,add_mul,mul_assoc] at hc
  have hw := spanLinear (L:=factor) ht
  exact ⟨hb N hn,storage hn (by omega),arithmetic hn (sizes hn) (by omega)⟩

