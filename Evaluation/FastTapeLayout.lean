import FastTapeBinary
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

structure Form where
  code : Code
  level : ℕ
  span : ℕ
  args : ℕ → List ℕ
  body : ℕ → ℕ → Part

-- Scratch addresses 0 through d. Argument words start at a > d.
def Loaded (M : Mem w) (a : ℕ) (xs : List ℕ) : Prop :=
  ∀ j v : ℕ, xs[j]? = some v → M (a+j) = (v:Word w)
def Keeps (M L : Mem w) (d : ℕ) := ∀ j, d < j → L j = M j

variable {M L D : Mem w} {xs ys : List ℕ} {d e f : ℕ} {p q : Form}

theorem Loaded.first (h : Loaded M a (i::xs)) : M a = (i:Word w) := h 0 i rfl
theorem Loaded.next (h : Loaded M a (i::xs)) : Loaded M (a+1) xs := by
  intro j v hj
  rw [show a+1+j=a+(j+1) by omega]
  exact h (j+1) v hj
theorem Loaded.left (h : Loaded M a (xs++ys)) : Loaded M a xs := by
  intro j v hj
  have ht : j < xs.length := by
    by_contra! hle
    rw [List.getElem?_eq_none hle] at hj
    contradiction
  exact h j v (by rw [List.getElem?_append_left ht,hj])
theorem Loaded.right (h : Loaded M a (xs++ys)) : Loaded M (a+xs.length) ys := by
  intro j v hj
  rw [add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hj]
theorem Loaded.transfer (h : Loaded M a xs) (hk : Keeps M L d) (ha : d < a) : Loaded L a xs := by
  intro j v hj
  rw [hk _ (by omega)]
  exact h j v hj
theorem Keeps.trans (h : Keeps M L d) (g : Keeps L D d) : Keeps M D d :=
  fun i hi => (g i hi).trans (h i hi)
theorem Keeps.up (h : Keeps M L d) (he : d ≤ e) : Keeps M L e :=
  fun i hi => h i (by omega)

def Works (R H : ℕ) (p : Form) :=
  ∀ {w d a : ℕ}, 22*R+1800 ≤ w → p.level ≤ d → d < a → ∀ (s : Bank w) (M : Mem w),
    Loaded M a (p.args H) →
    ∃ t L, Run (p.body d a) s M t L ∧ Keeps M L d ∧ Holds t (p.code.eval H)

structure Verified (p : Form) (e : ℕ) : Prop where
  budget : Width.Budget p.code e
  size : ∀ H, (p.args H).length = p.span
  works : ∀ {R H}, H+e ≤ R → Works R H p

theorem Verified.up (h : Verified p e) (hf : e ≤ f) : Verified p f :=
  ⟨h.budget.widen hf,h.size,fun hR => h.works (by omega)⟩

def stash (d : ℕ) := Part.save (d+1) 4 ⋄ .save (d+2) 5

theorem stashSpec (d : ℕ) {s : Bank w} {x : VecZ} (h : Holds s x) (M : Mem w) :
    ∃ t L, Run (stash d) s M t L ∧ Keeps M L (d+2) ∧ Saved L (d+1) x := by
  let v := point s (d+1)
  let A := Function.update M (d+1) (v 4)
  let t := point v (d+2)
  let L := Function.update A (d+2) (t 5)
  refine ⟨t,L,.seq (.save ..) (.save ..),?_,?_,?_⟩
  · intro j hj
    simp [L,A,show j ≠ d+1 by omega,show j ≠ d+2 by omega]
  · simp only [L,A,Function.update_of_ne (show d+1 ≠ d+2 by omega),Function.update_self]
    exact h.1
  · rw [show d+1+1=d+2 by omega]
    simp only [L,Function.update_self]
    exact h.2

