import FastTableCaps
import FastIndexInputs

namespace Rectangles.Analysis.Digits.Fast.RegularCount
open Line Line.Fixed Line.Build
open InterpWidth (capArray capTab)
open Online (blockCap boxCap mag pairCap)
variable {α : Type} {N M D e a b r : ℕ}

theorem signedMag {v : VecZ} (h : Fixed.fits D v) : mag v ≤ 2^D := by
  simp only [Fixed.fits, ← Int.natCast_natAbs] at h
  have ha : v.1.natAbs < 2^(D-1) := by exact_mod_cast h.1
  have hb : v.2.natAbs < 2^(D-1) := by exact_mod_cast h.2
  unfold mag
  cases D with
  | zero => simp at ha hb; omega
  | succ d => rw [pow_succ]; simp only [Nat.succ_sub_one] at ha hb; omega

def storedBlock (D : ℕ) (u : Box.Block) :=
  ∀ i < u.sums.size, ∀ v ∈ u.sums.getD i #[], Fixed.fits D v

theorem signedSums {u : Box.Block} (h : storedBlock D u) : blockCap u ≤ 2^D := by
  unfold Online.blockCap Online.square
  apply capArray #[]
  intro i hi
  apply capArray (0,0)
  intro j hj
  apply signedMag
  apply h i hi
  generalize u.sums.getD i #[] = vs at hj ⊢
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Option.getD_some]
  simp

theorem axisLimit {g : α → ℕ} (z : α) {f : ℤ → α} (h : ∀ i ∈ axisZ r, g (f i) ≤ e) :
    Online.cap g (axisStore r f) ≤ e := by
  unfold axisStore
  apply capTab z
  intro i
  apply h
  rw [axisZ,Finset.mem_Icc]
  omega

theorem writtenPlane {g : α → ℕ} (z : α) {f : VecZ → α}
    (h : ∀ k ∈ alphabetZ N M, g (f k) ≤ e) :
    Online.square g (writePlane N M f) ≤ e := by
  unfold Online.square writePlane
  apply axisLimit #[]
  intro x hx
  apply axisLimit z
  intro y hy
  exact h (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)

theorem writtenKeys {g : α → ℕ} (z : α) {f : Key → α}
    (h : ∀ k ∈ keysZ N M, g (f k) ≤ e) :
    Online.square (Online.square g) (writeKeys N M f) ≤ e := by
  unfold writeKeys
  apply writtenPlane #[]
  intro x hx
  apply writtenPlane z
  intro y hy
  exact h (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)

theorem writtenRows {f : OrderCode → Box.Block}
    (h : ∀ c ∈ orderCodes a b, storedBlock D (f c)) :
    Online.square pairCap (Catalogue.rows a b f) ≤ 2^D := by
  unfold Catalogue.rows Online.square
  apply capTab #[]
  intro i
  apply axisLimit (Box.empty,Box.empty)
  intro j hj
  rw [axisZ,Finset.mem_Icc] at hj
  have ht (w : Bool) : blockCap (f (((i.val:ℤ)+1,j),w)) ≤ 2^D := by
    apply signedSums
    apply h
    simp only [orderCodes,directions,Finset.mem_product,Finset.mem_Icc,Finset.mem_univ,and_true]
    omega
  exact max_le (ht false) (ht true)

theorem writtenBank (dirs : ℕ → ℕ → Array VecZ) {f : Shape → Key → OrderCode → Box.Block}
    (h : ∀ z ∈ shapeCodes N, ∀ k ∈ keysZ N globalCap, ∀ c ∈ orderCodes (2^z.1) (2^z.2),
      storedBlock D (f z k c)) :
    boxCap (Catalogue.bankFrom N dirs f) ≤ 2^D := by
  unfold Online.boxCap Online.square Catalogue.bankFrom
  apply capTab #[]
  intro i
  apply capTab ⟨#[],#[]⟩
  intro j
  dsimp only
  split
  · rename_i hsize
    have hz : (i.val,j.val) ∈ shapeCodes N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr i.isLt,Finset.mem_range.mpr j.isLt⟩,?_⟩
      rw [gridCard]
      exact hsize
    apply writtenKeys (g:=Online.square pairCap) #[]
    intro k hk
    exact writtenRows (h _ hz k hk)
  · exact Nat.zero_le _

end Rectangles.Analysis.Digits.Fast.RegularCount
