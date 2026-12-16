import FastPoleCore
import FastJobParts

namespace Rectangles.Analysis.Digits.Fast
open Line
namespace Level
def proper : Job → Prop
  | .row r => 0 < r.start ∧ 0 < r.step
  | _ => True

def orderly (N s e : ℕ) : Option Bundle → Prop
  | none => True
  | some z =>
    proper (partJob N s (width N 4) z.high) ∧
    proper (partJob N s (width N 3) z.mid) ∧
    proper (partJob N s (width N 2) z.low) ∧
    proper (leafJob N s e z.tail)

end Level

namespace Online
open Nodal (orders)
variable {α : Type}
def cap (f : α → ℕ) (v : Array α) :=
  v.toList.foldl (fun u x => max u (f x)) 0

theorem capGet {f : α → ℕ} {a : α} (ha : f a = 0) (v : Array α) (j : ℕ) :
    f (v.getD j a) ≤ cap f v := by
  have hh (t : List α) (b : ℕ) :
      b ≤ t.foldl (fun u x => max u (f x)) b ∧
      ∀ x ∈ t, f x ≤ t.foldl (fun u x => max u (f x)) b := by
    induction t generalizing b with
    | nil => simp
    | cons h t ih =>
      have hz := ih (max b (f h))
      refine ⟨le_trans (le_max_left _ _) hz.1, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact le_trans (le_max_right _ _) hz.1
      · exact hz.2 x ht
  by_cases h : j < v.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]
    exact (hh v.toList 0).2 _ (by simp)
  · simp [Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_gt h),ha]

def square (f : α → ℕ) := cap (cap f)
theorem sqGet {f : α → ℕ} {a : α} (ha : f a = 0) (v : Array (Array α)) (i j : ℕ) :
    f ((v.getD i #[]).getD j a) ≤ square f v :=
  (capGet ha _ _).trans (capGet (f:=cap f) (a:=#[]) rfl _ _)

def seriesCap (n : ℕ) (h : Fin n → Fin orders) (T : Series.Store) :=
  square (square (fun v => Interp.charge n (v ∘ h))) T

theorem chargeZero (n : ℕ) (h : Fin n → Fin orders) :
    Interp.charge n ((0 : Words.Vector) ∘ h) = 0 := by
  simp [Interp.charge,Interp.mass,Series.vector,List.ofFn_eq_map]

theorem fetchCap (n : ℕ) (h : Fin n → Fin orders) (T : Series.Store) (a : Series.Address) :
    Interp.charge n (Series.fetch T a ∘ h) ≤ seriesCap n h T :=
  (sqGet (f:=fun v : Words.Vector => Interp.charge n (v ∘ h)) (a:=0) (chargeZero n h) _ a.row a.count).trans
    (sqGet (f:=square (fun v : Words.Vector => Interp.charge n (v ∘ h))) (a:=#[]) rfl T a.level a.col)

end Online
end Rectangles.Analysis.Digits.Fast
