import FastBlockCore
import FastChartCore
import FastPoleArithmetic

namespace Rectangles.Analysis.Digits.Fast
open Line Line.Fixed
namespace Transfer
abbrev I := Fin 94

abbrev Coeffs := Array VecZ
abbrev Pile := List (ℕ × Coeffs)

end Transfer

namespace Level
open Transfer
open Series (Counted)
structure Part where
  far : Pile
  near : Data

structure Pieces where
  high : Option Part
  mid : Option Part
  low : Option Part
  tail : Leaf

-- The same denominator works for all three levels and for the two endpoints.
def absc (N s d : ℕ) : ℤ :=
  2*(s:ℤ)*Strip.cellCount N d - Strip.slopeNum N s d * Short.modulus N

def terms (N s d : ℕ) (v : Coeffs) : List VecZ :=
  let x := absc N s d
  List.ofFn fun i : Fin 94 =>
    Transfer.scaled (v.getD i.val 0) (x^i.val * Short.modulus N^(94-i.val))

def numerator (N s d : ℕ) (v : Coeffs) := (terms N s d v).sum

def combine (N s : ℕ) : Pile → Series.Counted VecZ
  | [] => ⟨0,0⟩
  | (d,v)::xs =>
    let t := combine N s xs
    ⟨numerator N s d v + t.data,(terms N s d v).length+t.reads⟩

def reduce (N s : ℕ) : Option Part → Counted (Option Reduced)
  | none => ⟨none,0⟩
  | some z =>
    let f := combine N s z.far
    ⟨some ⟨f.data,z.near⟩,f.reads⟩

def finish (N s : ℕ) : Option Pieces → Counted (Option EndData)
  | none => ⟨none,0⟩
  | some v =>
    let x := reduce N s v.high
    let y := reduce N s v.mid
    let z := reduce N s v.low
    ⟨some ⟨x.data,y.data,z.data,v.tail⟩,x.reads+y.reads+z.reads⟩

end Level

namespace TransferWidth
open Level Transfer Finset
open CyclicRow.Width (VectorFits)
open Tensor (Cap)
variable {N L : ℕ}

def CoeffOK (b : ℕ) (v : Coeffs) := ∀ i : I, Vec b (v.getD i.val 0)
def PileOK (b : ℕ) (x : Pile) := ∀ a ∈ x, CoeffOK b a.2

theorem centered (x m : ℤ) (hm : 0 < m) :
    |2*x-(2*(x/m)+1)*m| ≤ m := by
  have h := Int.emod_def x m
  have hu := Int.emod_lt_of_pos x hm
  have hl := Int.emod_nonneg x hm.ne'
  rw [abs_le]
  constructor <;> nlinarith only [h,hu,hl]

theorem abscissaFrom (hm : Scalar L (Short.modulus N)) (s d : ℕ) : Scalar L (absc N s d) := by
  rw [absc,Strip.slopeNum,mul_assoc]
  have hg : 0 < Short.modulus N := by unfold Short.modulus; positivity
  exact (centered _ _ hg).trans ((le_abs_self _).trans hm)

def weightAt (N s d : ℕ) (i : I) := (absc N s d)^i.val * Short.modulus N^(94-i.val)
def EvalOK (N L s d : ℕ) (v : Coeffs) :=
  let g := fun i : I => scaled (v.getD i.val 0) (weightAt N s d i)
  Scalar L (absc N s d) ∧ (∀ i, Scalar (94*L) (weightAt N s d i)) ∧
  (∀ i, VectorFits (190*L) (g i)) ∧
  (∀ S : Finset I, VectorFits (191*L) (∑ i ∈ S, g i)) ∧
    VectorFits (191*L) (Level.numerator N s d v)

theorem evaluationFrom (hm : Scalar L (Short.modulus N)) (hl : 32 ≤ L) (s d : ℕ)
    {v : Coeffs} (hv : CoeffOK (2^(10*L)) v) : EvalOK N L s d v := by
  unfold EvalOK
  intro g
  have ha := abscissaFrom hm s d
  have hw (i : I) : Scalar (94*L) (weightAt N s d i) := by
    have hh := (power ha i.val).prod (power hm (94-i.val))
    rw [← mul_add,Nat.add_sub_of_le i.isLt.le,mul_comm L 94] at hh
    exact hh
  have hg (i : I) : VectorFits (190*L) (g i) :=
    widen (scale ((hv i).bits (le_rfl : Cap (2^(10*L)) (10*L))) (hw i)) (by omega)
  have hu (S : Finset I) : VectorFits (191*L) (∑ i ∈ S, g i) := by
    have hc : Cap S.card L := by
      have hh := card_le_univ S
      rw [Fintype.card_fin] at hh
      exact hh.trans ((show 94 ≤ 2^8 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    exact widen (vectorSum S g hg hc) (by omega)
  refine ⟨ha,hw,hg,hu,?_⟩
  rw [Level.numerator,terms,Fin.sum_ofFn]
  exact hu univ

theorem combinedFrom (hm : Scalar L (Short.modulus N)) (hl : 32 ≤ L) (s : ℕ)
    {x : Pile} (hv : PileOK (2^(10*L)) x) :
    Vec (2^(191*L)*x.length) (Level.combine N s x).data := by
  induction x with
  | nil => exact zeroV _
  | cons a xs ih =>
    obtain ⟨d,v⟩ := a
    have h := evaluationFrom hm hl s d (hv (d,v) List.mem_cons_self)
    have hh := ih (fun z hz => hv z (List.mem_cons_of_mem _ hz))
    rw [Level.combine,List.length_cons,Nat.mul_succ,add_comm]
    exact (ofBits h.2.2.2.2).add hh

end TransferWidth
end Rectangles.Analysis.Digits.Fast
