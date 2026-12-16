import FastTransferReady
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

open CyclicRow.Ram (Performs PerformsProduct projectRuns productRuns)
open CyclicRow.Ram.Tape.Gen (Sim)
open WidthProof (span)
def budget (n L : ℕ) := 200*L+leafCost n L

theorem costLinear (n a P : ℕ) (hp : 0 < P) :
    budget n (a*P) ≤ budget n a * P := by
  have h1 := Nat.mul_le_mul_right (n*n) (show 1 ≤ P from hp)
  have h2 := Nat.mul_le_mul_right n (show 1 ≤ P from hp)
  have h3 := Nat.mul_le_mul_right (n*n*n) (show 1 ≤ P from hp)
  unfold budget leafCost mixCost
  nlinarith only [h1,h2,h3]

def Fits (N W R : ℕ) : Prop :=
  2*R+2 ≤ W ∧
  (∀ x y : ℤ, Scalar R x → Scalar R y → PerformsProduct N W x y) ∧
  (∀ x y : ℤ, RoundRaw R x y → Performs N W R x y)


def StageRuns (N W L d D : ℕ) (w p : Bool) (C : ChildZ) :=
  ∀ j < N.sqrt/d, ∀ t, ∀ i : I,
    let g := Catalogue.makeLine Catalogue.columns i.val
    let x := changeAt N d D j t w p C
    let z := Transfer.ratio (Direct.bits N) g.den (Transfer.dot g x)
    Performs N W (7*L) (z.re*2^(coeffBits N+2)) z.den ∧
    Performs N W (7*L) (z.im*2^(coeffBits N+2)) z.den

theorem stageRuns {W : ℕ} (hf : Fits N W (7*L)) (ht : tracked N L d D w p C) :
    StageRuns N W L d D w p C := by
  intro j hj t i
  have hh := ((ht j hj t).2 i).2.2.1
  obtain ⟨_,_,_,_,_,_,hx,hy,_⟩ := hh
  exact ⟨hf.2.2 _ _ hx,hf.2.2 _ _ hy⟩

def LayersRun (N W L : ℕ) (w p : Bool) :=
  let v := levelsAt N w p
  let l := Level.width N 2
  let m := Level.width N 3
  let h := Level.width N 4
  StageRuns N W L l m w p none ∧
  StageRuns N W L m h w p (Level.choose N l m v.low) ∧
  StageRuns N W L h 0 w p (Level.choose N m h v.mid)

theorem layersRun {W : ℕ} (hf : Fits N W (7*L)) (ht : LayersOK N L w p) :
    LayersRun N W L w p := by
  obtain ⟨hl,hm,hh,_⟩ := ht
  exact ⟨stageRuns hf hl.1,stageRuns hf hm.1,stageRuns hf hh.1⟩


def calls (N d : ℕ) :=
  ∑ _j ∈ range (N.sqrt/d), ∑ _t ∈ range (16*N.sqrt*localSize N d), ∑ _i : I, (2 : ℕ)

def totalCalls (N : ℕ) := 4*(calls N (Level.width N 4) + calls N (Level.width N 3) +
  calls N (Level.width N 2))

theorem countCalls (hn : 2^32 ≤ N) : totalCalls N ≤ (4*188*393216)*N := by
  have he (d : ℕ) : calls N d = 188*Line.localSlots N d := by
    change calls N d = 188*((N.sqrt/d)*(16*N.sqrt*localSize N d))
    simp [calls,I]
    ring
  unfold totalCalls
  simp only [he]
  have h : Line.localSlots N (Level.width N 4) + Line.localSlots N (Level.width N 3) +
      Line.localSlots N (Level.width N 2) ≤ 393216*N := Line.localTotal hn
  omega

def Charges (N a A P : ℕ) :=
  let step := 12*(7*(a*P)+1)+17
  let c := (4*188*393216)*(12*(7*a+1)+17)
  totalCalls N * step ≤ c*N*P ∧
  totalCalls N * (6*(A*P)*step) ≤ (6*A*c)*N*P^2

theorem charges (hn : 2^32 ≤ N) (a A : ℕ) : Charges N a A (precision N) := by
  have hp : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have he : 12*(7*(a*precision N)+1)+17 ≤ (12*(7*a+1)+17)*precision N := by
    nlinarith only [hp]
  unfold Charges
  intro step c
  have ht : totalCalls N * step ≤ c*N*precision N :=
    (Nat.mul_le_mul (countCalls hn) he).trans (by unfold c; exact le_of_eq (by ring))
  refine ⟨ht,?_⟩
  rw [← mul_assoc, mul_comm (totalCalls N),mul_assoc]
  exact (Nat.mul_le_mul_left _ ht).trans (le_of_eq (by ring))

def Verified (n N C L W : ℕ) : Prop :=
  CyclicRow.Ram.Tape.Gen.Bounds n N C ∧ WidthProof.Storage N W ∧
  WidthProof.Arithmetic N W (factor*precision N) ∧
  Bounds N L ∧ (∀ R ≤ budget n L, Fits N W R) ∧
  (∀ w p, LayersOK N L w p ∧ LayersRun N W L w p) ∧
  (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
    Routed N L s l r p (Direct.select (NodeEval.prepare N) w p))

attribute [local irreducible] span slope budget
theorem fits {W R : ℕ} (hn : 2^32 ≤ N) (hp : precision N ≤ W)
    (hw : 2*R+2 ≤ W) : Fits N W R := by
  have he : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
  have hx : N < 2^W := Nat.lt_of_lt_of_le (by omega : N < 2^precision N)
    (Nat.pow_le_pow_right (by decide) hp)
  exact ⟨hw,fun _ _ h g => productRuns hn hx (h.prod g) (by omega),
    fun _ _ h => projectRuns hn hx h hw⟩

theorem assemble (hn' : n = orders) (M : ℕ) (hm : Cap (mat Transfer.line) M) :
    ∃ code A B C, 0 < A ∧ Sim n code A B C ∧ ∀ N, 2^32 ≤ N →
      Verified n N C (slope M*precision N) (A*precision N) ∧ Charges N (slope M) A (precision N) := by
  obtain ⟨code,A,B,C,hA,hp,hb⟩ := CyclicRow.Ram.Tape.Gen.allChecks hn'
    (2*span factor+factor+4+2*budget n (slope M)+2)
  refine ⟨code,A,B,C,lt_of_le_of_lt (Nat.zero_le _) hA,hp,fun N hn => ⟨?_,charges hn _ _⟩⟩
  have ht : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have hc := Nat.mul_le_mul_right (precision N) hA.le
  simp only [add_mul,mul_assoc] at hc
  have hw := WidthProof.spanLinear (L:=factor) ht
  have hz := costLinear n (slope M) (precision N) ht
  have hs := bounds hn M hm
  have hf : ∀ R ≤ budget n (slope M*precision N), Fits N (A*precision N) R :=
    fun _ _ => fits hn (by omega) (by omega)
  have he := hf (7*(slope M*precision N)) (by unfold budget; omega)
  exact ⟨hb N hn,WidthProof.storage hn (by omega),
    WidthProof.arithmetic hn (WidthProof.sizes hn) (by omega),hs,
    hf,fun w p => let h := layers hn hs.toSize w p; ⟨h,layersRun he h⟩,
    fun _ l _ hx hr w p => selected hn hs hx hr w p l⟩

theorem existsMat (a : ℕ) : ∃ M, Cap a M := ⟨_,Nat.le_pow_clog (by decide : 1 < 2) a⟩

theorem uniform :
    ∃ M code A B C, 0 < A ∧ Sim orders code A B C ∧ ∀ N, 2^32 ≤ N →
      Verified orders N C (slope M*precision N) (A*precision N) ∧ Charges N (slope M) A (precision N) := by
  obtain ⟨M,hM⟩ := existsMat (mat Transfer.line)
  exact ⟨M,assemble rfl M hM⟩
