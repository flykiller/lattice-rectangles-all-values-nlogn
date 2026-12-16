import FastCalcGrid
import FastSeedBank

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace Cells.Calc
open Line Line.Fixed
variable {α ι : Type} {E : α → ι → ℤ}
variable {f g : α → ℤ} {n m : α → ℕ}

variable {N s a b : α → ℕ} {k : ℕ} {v : α → Fin k → VecZ} {u : α → Vector VecZ k}
open Regular

def Roots (E : α → ι → ℤ) (u : α → Vector VecZ k) :=
  ∀ i : Fin k, V E (fun x ↦ (u x)[i.val]'i.isLt)

theorem Roots.table (ht : Roots E u) (j i : Fin k) :
    V E (fun x ↦ Interp.table k (u x) j i) :=
  ht ⟨i.val*j.val%k,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem component (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (hv : ∀ i, V E (fun x ↦ v x i)) (hu : Roots E u) (j : Fin k) :
    B E (fun x ↦ componentZ k (a x) (b x) (v x) (u x) j) := by
  have hd := V.dot hv (v := fun x ↦ Interp.table k (u x) j) (hu.table j)
  exact ⟨F.ratio (n := fun x ↦ b x+a x) hd (shiftAdd hb ha) (Num.const k),V.mass hv⟩

theorem coefficient (h : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (hv : ∀ i, V E (fun x ↦ v x i)) (hu : Roots E u) (j : Fin k) :
    B E (fun x ↦ Regular.coefficient k (N x) (a x) (b x) (v x) (u x) j) :=
  (component ha hb hv hu j).product (B.nat (((Num.const 16).mul h.radius).pow j.val))

structure Coeff (E : α → ι → ℤ) (k : ℕ) (T : α → Regular.Bank) : Prop where
  scale : F E (fun x ↦ (T x).scale)
  data : ∀ i < k, B E (fun x ↦ (T x).data.getD i (natZ 0))

/-- The arithmetic inputs to this construction are the sample and phase
    tables and the common factor, not a table of completed coefficients. -/
theorem build (h : Grid E N s)
    (ha : Z E (fun x ↦ 2^a x)) (hb : Z E (fun x ↦ 2^b x))
    (hv : ∀ i, V E (fun x ↦ v x i))
    (hu : Roots E (fun x ↦ Interp.roots k (a x)))
    (hc : V E (fun x ↦ (Regular.common (N x)).eval (a x))) :
    Coeff E k (fun x ↦ Regular.build k (N x) (a x) (b x) (v x)) := by
  refine ⟨F.ratio hc ha (Num.const 1),fun i hi ↦ ?_⟩
  apply (coefficient h ha hb hv hu ⟨i,hi⟩).eq
  intro x
  simp only [Regular.build,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hi,
    Option.getD_some]

end Cells.Calc
end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
