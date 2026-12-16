import SharedOrder
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {A B : ℕ} {a b : ℤ} {p q : VecZ}
abbrev OrderCode := VecZ × Bool
def orderCodes (A B : ℕ) := directions A B ×ˢ (univ : Finset Bool)
def orderCode (A B : ℕ) (a b : ℤ) := (directionZ A B a b,flipped a b)
def projZ (a b : ℤ) (p : VecZ) := a*p.1+b*p.2
def surrogate (B : ℕ) (c : OrderCode) (p : VecZ) :=
  sortKey B c.1 c.2 p.1 p.2
theorem codeMem (A B : ℕ) (a b : ℤ) : orderCode A B a b ∈ orderCodes A B :=
  mem_product.mpr ⟨directionMem _ _ _ _,mem_univ _⟩
theorem gridCard (A B : ℕ) : (gridBox A B).card = (A+1)*(B+1) := by
  rw [gridBox,card_product,Int.card_Icc,Int.card_Icc]
  simp
theorem codesCard (A B : ℕ) : (orderCodes A B).card ≤ 6*(gridBox A B).card := by
  rw [orderCodes,card_product,directions,card_product,Int.card_Icc,Int.card_Icc,gridCard]
  rw [show (univ : Finset Bool).card = 2 by decide,
    show ((B:ℤ)+1+1-1).toNat = B+1 by omega,
    show ((A:ℤ)+1+1-(-(A:ℤ)-1)).toNat = 2*A+3 by omega]
  nlinarith
theorem respectsProjection (hp : p ∈ gridBox A B) (hq : q ∈ gridBox A B)
    (h : surrogate B (orderCode A B a b) p ≤ surrogate B (orderCode A B a b) q) :
    projZ a b p ≤ projZ a b q := by
  simp only [gridBox,mem_product,mem_Icc] at hp hq
  by_contra! hbad
  have hx : |p.1-q.1| ≤ (A:ℤ) := abs_le.mpr (by omega)
  have hy : |p.2-q.2| ≤ (B:ℤ) := abs_le.mpr (by omega)
  unfold projZ at hbad
  have hh := proxyPos hx hy (a:=a) (b:=b) (by linarith)
  have subKey (d : VecZ) (f : Bool) :
      sortKey B d f (p.1-q.1) (p.2-q.2) =
      sortKey B d f p.1 p.2 - sortKey B d f q.1 q.2 := by
    cases f <;> simp [sortKey,score] <;> ring
  rw [subKey] at hh
  exact (not_lt_of_ge h) (sub_pos.mp hh)

def permZ (A B : ℕ) (c : OrderCode) :=
  sortedByZ (gridBox A B) (surrogate B c)

theorem projectionSorted (A B : ℕ) (a b : ℤ) :
    (permZ A B (orderCode A B a b)).Pairwise (fun i j => projZ a b i ≤ projZ a b j) := by
  obtain ⟨he,_,hs⟩ := sortedProperties (gridBox A B) (surrogate B (orderCode A B a b))
  apply hs.imp_of_mem
  intro i j hi hj h
  exact respectsProjection (he ▸ List.mem_toFinset.mpr hi) (he ▸ List.mem_toFinset.mpr hj) h

theorem permLength (A B : ℕ) (c : OrderCode) :
    (permZ A B c).length = (gridBox A B).card := by
  obtain ⟨he,hn,_⟩ := sortedProperties (gridBox A B) (surrogate B c)
  rw [← he,List.toFinset_card_of_nodup hn]
  rfl
end Rectangles.Analysis.Line
