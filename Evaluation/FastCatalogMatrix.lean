import FastCatalogColumn
namespace Rectangles.Analysis.Digits.Fast.Catalogue
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}


open Transfer (I Weights)

abbrev Columns := Array (Array ℤ × ℤ)
def columns : Columns := Array.ofFn column

def atEntry (T : Columns) (j : ℕ) (i : I) : ℚ :=
  if h : j < 94 then ratio (T.getD i.val (#[],1)) ⟨j,h⟩ else 0

theorem atEntryEq (j : ℕ) (i : I) : atEntry columns j i = Transfer.entry j i := by
  rw [atEntry,columns,tabGet _ _ i.isLt]
  split
  · exact columnEq i _
  · rename_i h
    have hu : Set.InjOn Transfer.points (↑(univ : Finset I)) := by
      intro x _ y _ he
      simp only [Transfer.points,sub_left_inj,div_left_inj₀ (by norm_num : (524288:ℚ) ≠ 0),
        Nat.cast_inj] at he
      exact Wide.sorted.injective he
    symm
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [Lagrange.natDegree_basis hu (mem_univ i),card_univ,Fintype.card_fin]
    omega

def makeLine (T : Columns) (j : ℕ) : Weights :=
  let v := Array.ofFn (atEntry T j)
  let a := fun i : I => v.getD i.val 0
  let d := (List.ofFn fun i : I => (a i).den).prod
  ⟨d,fun i => (a i).num * (d/(a i).den:ℕ)⟩

theorem makeLineEq : makeLine columns = Transfer.line := by
  funext j
  have he (i : I) : (Array.ofFn (atEntry columns j)).getD i.val 0 = Transfer.entry j i :=
    (tabGet _ _ i.isLt).trans (atEntryEq _ _)
  simp only [makeLine,he,Fin.prod_ofFn,Transfer.line,Transfer.common]

def massQ (T : Columns) : ℚ :=
  (List.ofFn fun i : I =>
    (List.ofFn fun j : I => |atEntry T j.val i|).sum).sum

theorem massEq : (massQ columns:ℝ) = matrixMass := by
  simp only [massQ, Fin.sum_ofFn, Rat.cast_sum, Rat.cast_abs, atEntryEq,
    matrixMass,rowMass, ← Transfer.entryEq,Complex.norm_ratCast]
  rw [Finset.sum_comm,← Fin.sum_univ_eq_sum_range]

def bitsQ (T : Columns) := Nat.clog 2 (⌈massQ T⌉₊+1)

theorem bitsEq : bitsQ columns = matrixBits := by
  have he : ⌈massQ columns⌉₊ = ⌈matrixMass⌉₊ := by
    apply eq_of_forall_ge_iff
    intro j
    rw [Nat.ceil_le,Nat.ceil_le,← massEq,← Rat.cast_le (K:=ℝ),Rat.cast_natCast]
  rw [bitsQ,he,matrixBits]

theorem orderEq : Nodal.stepsFor (bitsQ columns) + 1 = orders := by
  rw [bitsEq]
