import FastRadialAnswers
import FastRadialCost
import FastRadialRead
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Safe Far Level Single
open CyclicRow.Width (Small VectorFits RoundRaw Products ShrinkFits shrinkFits products powSmall rounding)
open TransferWidth (Fr)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n L d e q B : ℕ} {w p : Bool} {v u : VecZ}

open Nodal (orders)
open TransferWidth (Routed)
attribute [local irreducible] matrixBits Catalogue.columns Catalogue.bitsQ Direct.sources NodeEval.nodes
  Catalogue.makeLine RegData.vector LeafBank.material Level.build

theorem prepared (N : ℕ) (w p : Bool) :
    let a := Direct.select (Radial.prepare N) w p
    let x := Direct.select (RootBank.prepare N) w p
    a.points = points N ∧
    a.N = x.N ∧ a.q = x.q ∧ a.n = x.n ∧ a.j = x.j ∧
      a.leafBits = x.leafBits ∧ a.tree = x.tree := by
  have he : Direct.select (Radial.prepare N) w p = Radial.setup Radial.build N w p := by
    cases w <;> cases p <;> rfl
  have hx : Direct.select (RootBank.prepare N) w p = RootBank.setup N w p := by
    cases w <;> cases p <;> rfl
  rw [he,hx]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem routed {L s l r : ℕ} (N : ℕ) (w p : Bool)
    (h : Routed N L s l r p (Direct.select (RootBank.prepare N) w p)) :
    Routed N L s l r p (Direct.select (Radial.prepare N) w p) := by
  obtain ⟨_,hN,hq,hn,hj,hb,ht⟩ := prepared N w p
  unfold Routed
  rw [hN,hq,hn,hj,hb,ht]
  exact h


def Column (N W : ℕ) (T : Single.Bank) :=
  T.rotations = RootBank.table (denominator N) (RootBank.prec N) ∧
  T.magnitudes.size = N.sqrt+1 ∧
  (∀ i ≤ N.sqrt, Computes N W (RootBank.prec N) i (T.magnitudes.getD i 0)) ∧
  (∀ s i, i ≤ N.sqrt → QueryOK N (256*precision N+3) s (bitsAt N) i T)

theorem column (hn : 2^32 ≤ N) (hw : 8192*precision N ≤ W) (w p : Bool) :
    Column N W (Direct.select (Radial.prepare N) w p).points := by
  rw [(prepared N w p).1]
  refine ⟨rfl,?_,?_,fun s _ hi => queryOK hn s hi⟩
  · simp only [points,Radial.build,makeColumn,Array.size_ofFn]
  · intro i hi
    simp only [points,Radial.build,columnEq _ _ _ (Nat.lt_succ_of_le hi)]
    exact computes hn hw hi (show RootBank.prec N ≤ 256*precision N by
      have := RootBank.limit hn; omega)

def Correct (N : ℕ) :=
  ∀ s l r : ℕ, s < grid N → 1 ≤ l → r ≤ N.sqrt → ∀ w p : Bool,
    let a := Direct.query (Radial.prepare N) s l r w p
    0 < a.den ∧ (l > r → Series.val a = 0) ∧
    ‖Series.val a - Rectangles.Paper.T06.sum N s l r w p‖^8 *
      (N:ℝ)^(if w then 19 else 23 : ℕ) ≤ 1


theorem uniform :
    ∃ M code A B C, 0 < A ∧ CyclicRow.Ram.Tape.Gen.Sim orders code A B C ∧
    ∀ N, 2^32 ≤ N →
      let P := precision N
      let W := A*P
      let L := TransferWidth.slope M*P
      let D := RootBank.charge A + Radial.factor A
      TransferWidth.Verified orders N C L W ∧ TransferWidth.Charges N (TransferWidth.slope M) A P ∧
      Correct N ∧ RootBank.Seeds N W ∧
      (∀ w p, Column N W (Direct.select (Radial.prepare N) w p).points) ∧
      (∀ s l r, s < grid N → r ≤ N.sqrt → ∀ w p,
        Routed N L s l r p (Direct.select (Radial.prepare N) w p)) ∧
      (∀ e ≤ 8*(256*P+3)+35, TransferWidth.Fits N W e) ∧
      both N W ≤ D*N*P ∧ both N W*(6*W) ≤ (6*A*D)*N*P^2 := by
  obtain ⟨M,code,A,B,C,hA,hp,hv⟩ := RootBank.uniform
  refine ⟨M,code,A,B,C,hA,hp,?_⟩
  intro N hn P W L D
  obtain ⟨hs,hc,_,hz,_,hr,_⟩ := hv N hn
  have hw : 8192*precision N ≤ W := RootBank.wide (A:=M) (hs.2.2.2.2.1 _ le_rfl) rfl
  have ht : 0 < precision N := Nat.clog_pos (by decide) (by omega)
  have he (e : ℕ) (hh : e ≤ 8*(256*P+3)+35) : TransferWidth.Fits N W e := by
    unfold P at hh
    exact TransferWidth.fits hn (by omega) (by omega)
  exact ⟨hs,hc,answers hn,hz,column hn hw,
    fun s l r h1 h2 w p => routed N w p (hr s l r h1 h2 w p),he,total hn A⟩
