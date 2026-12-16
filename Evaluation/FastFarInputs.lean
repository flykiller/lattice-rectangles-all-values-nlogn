import FastFarCore
import FastBundleInputs

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
open TransferWidth (Scalar PileOK)
variable {L D B M N n s q e : ℕ}

theorem farCombined (hl : 32 ≤ L) (hp : precision N + 1 ≤ L)
    {x : Transfer.Pile} (hv : PileOK (2^(10*L)) x) (hx : x.length ≤ 3) (s : ℕ) :
    Bounded (191*L+2) (combine N s x).data := by
  have hm : Scalar L (Short.modulus N) := by
    have he : Short.modulus N = (grid N:ℤ) := by simp [Short.modulus,grid]
    rw [he]
    exact scalarNat (gridFits hp)
  have hc : Tensor.Cap x.length 2 := by unfold Tensor.Cap; omega
  exact (TransferWidth.combinedFrom hm hl s hv).bits
    ((show Tensor.Cap (2^(191*L)) (191*L) from le_rfl).times hc)

def partReady (L D M : ℕ) : Option Part → Prop
  | none => True
  | some z => PileOK (2^(10*L)) z.far ∧ z.far.length ≤ 3 ∧ match z.near with
      | .flat _ => True
      | .box C (_,u) => ValidBox M C ∧ Online.blockCap u ≤ 2^D

theorem reducedReady (hl : 32 ≤ L) (hp : precision N + 1 ≤ L) (hm : 191*L+2 ≤ M)
    {x : Option Part} (hx : partReady L D M x) (s : ℕ) :
    partStored M D (reduce N s x).data := by
  cases x with
  | none => trivial
  | some z =>
    rw [partReady] at hx
    exact ⟨(farCombined hl hp hx.1 hx.2.1 s).up hm,hx.2.2⟩

def piecesReady (L D B M n N e : ℕ) : Option Pieces → Prop
  | none => True
  | some z => partReady L D M z.high ∧ partReady L D M z.mid ∧ partReady L D M z.low ∧
      leafStored B n (e-floorBlock (width N 2) e) z.tail

theorem finishedReady (hl : 32 ≤ L) (hp : precision N + 1 ≤ L) (hm : 191*L+2 ≤ M)
    {x : Option Pieces} (hx : piecesReady L D B M n N e x) (s : ℕ) :
    endStored M D B n N e (finish N s x).data := by
  cases x with
  | none => trivial
  | some z =>
    rw [piecesReady] at hx
    exact ⟨reducedReady hl hp hm hx.1 s,reducedReady hl hp hm hx.2.1 s,
      reducedReady hl hp hm hx.2.2.1 s,hx.2.2.2⟩

def packedEnd (n q N s e : ℕ) (x : Option Pieces) :=
  (emit q n (narrow N e n (finish N s x).data).data).data

theorem packedReady (hl : 32 ≤ L) (hp : precision N + 1 ≤ L) (hm : 191*L+2 ≤ M)
    (hd : D + 1 ≤ M) (hb : B ≤ M) {x : Option Pieces} (hx : piecesReady L D B M n N e x)
    (s q : ℕ) : ∀ t, packedEnd n q N s e x = some t → bundleInput M n q t :=
  emittedBundle hd hb (finishedReady hl hp hm hx s) q

end Rectangles.Analysis.Digits.Fast.RegularCount
