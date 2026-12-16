import FastSingleBound
import FastSingleConvert

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Level
variable {L n q N : ℕ}

def singleBank (N : ℕ) :=
  Single.build N N.sqrt (Single.needed N (Single.bits N.sqrt (coeffBits N + 7)))

def answerInput (L n N : ℕ) : Interp.Answer → Prop
  | .empty => True
  | .one j => j ≤ N.sqrt
  | .row r v t => DoneData L L n N (.row r v t)

theorem oneAnswer (hn : 2^32 ≤ N) (hl : 151*precision N ≤ L)
    {x : Interp.Answer} (hx : answerInput L n N x) (s : ℕ) (w p : Bool) :
    DoneData L L n N (Single.finish N s N.sqrt (coeffBits N+7) w p (singleBank N) x) := by
  cases x with
  | empty => exact (fitsNat (Nat.zero_le (2^L))).frac
  | one j =>
    have hN : 2 ≤ N := by omega
    have hp := (largeGrid hn).room
    have hc := coeffLinear hN
    exact (scalarTerm hN s (coeffBits N+7) (show j ≤ N.sqrt from hx) w p).up (by omega)
  | row => exact hx

def bundleInput (L n q : ℕ) (t : Bundle) :=
  smallInput L n q t.high ∧ smallInput L n q t.mid ∧ smallInput L n q t.low ∧
  ∀ i < n, ∀ r ≤ i, Bounded L (item t.tail i r).1 ∧ Bounded L (item t.tail i r).2

def beforeSingle (L n q N : ℕ) : Interp.Output → Prop
  | none => True
  | some (t,f,g,h,j) => bundleInput L n q t ∧ answerInput L n N f ∧ answerInput L n N g ∧
      answerInput L n N h ∧ answerInput L n N j

theorem singleEnd (hn : 2^32 ≤ N) (hl : 151*precision N ≤ L)
    {x : Interp.Output} (hx : beforeSingle L n q N x) (s : ℕ) (w p : Bool) :
    endpointInput L n q N
      (Single.convert N s N.sqrt (coeffBits N+7) w p (singleBank N) x) := by
  match x with
  | none => trivial
  | some (t,f,g,h,j) =>
    rw [beforeSingle] at hx
    obtain ⟨⟨ha,hb,hc,hd⟩,hf,hg,hh,hj⟩ := hx
    exact ⟨ha,hb,hc,hd,oneAnswer hn hl hf s w p,oneAnswer hn hl hg s w p,
      oneAnswer hn hl hh s w p,oneAnswer hn hl hj s w p⟩

theorem singleBoth (hn : 2^32 ≤ N) (hl : 151*precision N ≤ L)
    {x : Interp.Output × Interp.Output} (hx : beforeSingle L n q N x.1)
    (hy : beforeSingle L n q N x.2) (s : ℕ) (w p : Bool) :
    let y := Single.applyBoth N s N.sqrt (coeffBits N+7) w p (singleBank N) x
    endpointInput L n q N y.1 ∧ endpointInput L n q N y.2 :=
  ⟨singleEnd hn hl hx s w p,singleEnd hn hl hy s w p⟩

#print axioms oneAnswer
#print axioms singleBoth
end Rectangles.Analysis.Digits.Fast.RegularCount
