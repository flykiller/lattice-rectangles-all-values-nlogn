import SharedPermutation
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {A B : ℕ}

def columnZ (A B : ℕ) (g : VecZ → ℂ) (c : OrderCode) :=
  (running g (permZ A B c) 0).toArray
def columnRead (A B : ℕ) (g : VecZ → ℂ) (a b e : ℤ) :=
  let c := orderCode A B a b
  let k := binaryRank (fun i => projZ a b i ≤ e) (permZ A B c).toArray
  (columnZ A B g c).getD k 0

def regionZ (A B : ℕ) (a b l r : ℤ) :=
  (gridBox A B).filter (fun i => l < projZ a b i ∧ projZ a b i ≤ r)
def intervalRead (A B : ℕ) (g : VecZ → ℂ) (a b l r : ℤ) :=
  columnRead A B g a b r - columnRead A B g a b l

theorem columnReadEq (A B : ℕ) (g : VecZ → ℂ) (a b e : ℤ) :
    columnRead A B g a b e =
      ∑ i ∈ (gridBox A B).filter (fun i => projZ a b i ≤ e), g i := by
  let c := orderCode A B a b
  let xs := permZ A B c
  obtain ⟨he,hn,_⟩ := sortedProperties (gridBox A B) (surrogate B c)
  have hh : isFront (fun i => projZ a b i ≤ e) xs :=
    (projectionSorted _ _ _ _).imp (by intro i j h; exact fun h' => h.trans h')
  have hs := runningSum g hh hn 0
  rw [zero_add,show xs.toFinset = gridBox A B from he] at hs
  change (running g xs 0).toArray.getD (binaryRank (fun i => projZ a b i ≤ e) xs.toArray) 0 = _
  rw [binaryExact hh,Array.getD_eq_getD_getElem?,List.getElem?_toArray,hs,Option.getD_some]
  congr 2

theorem intervalReadEq (A B : ℕ) (g : VecZ → ℂ) (a b : ℤ) {l r : ℤ} (h : l ≤ r) :
    intervalRead A B g a b l r = ∑ i ∈ regionZ A B a b l r, g i := by
  rw [intervalRead,columnReadEq,columnReadEq,← sum_sdiff_eq_sub]
  · congr 1
    ext i
    simp only [mem_sdiff,mem_filter,regionZ]
    constructor
    · rintro ⟨⟨hx,hr⟩,hn⟩; exact ⟨hx,lt_of_not_ge (fun h => hn ⟨hx,h⟩),hr⟩
    · rintro ⟨hx,hl,hr⟩; exact ⟨⟨hx,hr⟩,fun ht => (not_le.mpr hl) ht.2⟩
  · intro i hi
    have hm := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm.1,hm.2.trans h⟩

theorem bankSpace (A B : ℕ) (g : VecZ → ℂ) :
    ∑ c ∈ orderCodes A B, (columnZ A B g c).size ≤
      6*(gridBox A B).card*((gridBox A B).card+1) := by
  simp only [columnZ,List.size_toArray,runningSize,permLength,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (codesCard A B)

theorem tableDepth (A B : ℕ) :
    Nat.clog 2 ((sortedByZ (directions A B) tilt).toArray.size + 1) ≤
      Nat.clog 2 (3*(gridBox A B).card+1) ∧
    ∀ c, Nat.clog 2 ((permZ A B c).toArray.size+1) =
      Nat.clog 2 ((gridBox A B).card+1) := by
  constructor
  · apply Nat.clog_mono_right
    have h := codesCard A B
    rw [orderCodes,card_product,show (univ : Finset Bool).card = 2 by decide] at h
    rw [List.size_toArray,sortedByZ,(List.mergeSort_perm _ _).length_eq,length_toList]
    omega
  · intro c; rw [List.size_toArray,permLength]

-- Both cells and subsequent sample points supply only the query coefficients.
def combineZ {ι : Type} (I : Finset ι) (G : ι → VecZ → ℂ) (c : ι → ℂ)
    (A B : ℕ) (a b l r : ℤ) :=
   ∑ j ∈ I, c j * intervalRead A B (G j) a b l r

theorem combineEq {ι : Type} (I : Finset ι) (G : ι → VecZ → ℂ) (c : ι → ℂ)
    (A B : ℕ) (a b : ℤ) {l r : ℤ} (h : l ≤ r) :
    combineZ I G c A B a b l r =
    ∑ i ∈ regionZ A B a b l r, ∑ j ∈ I, c j * G j i := by
  simp only [combineZ,intervalReadEq _ _ _ _ _ h,mul_sum]
  exact sum_comm

end Rectangles.Analysis.Line
