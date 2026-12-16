import SampleCost
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset
open scoped Classical

structure Run (α : Type) where
  out : α
  cost : ℕ

variable {α : Type}
-- One visit per comparison and one terminal visit.
def weave (le : α → α → Bool) : ℕ → List α → List α → Run (List α)
  | 0, xs, _ => ⟨xs,1⟩
  | _+1, [], ys => ⟨ys,1⟩
  | _+1, x::xs, [] => ⟨x::xs,1⟩
  | k+1, x::xs, y::ys =>
    if le x y then
      let r := weave le k xs (y::ys)
      ⟨x::r.out,r.cost+1⟩
    else
      let r := weave le k (x::xs) ys
      ⟨y::r.out,r.cost+1⟩

theorem weaveSpec (le : α → α → Bool) (k : ℕ) (xs ys : List α)
    (h : xs.length+ys.length ≤ k) :
    (weave le k xs ys).out = List.merge xs ys le ∧
    (weave le k xs ys).cost ≤ xs.length+ys.length+1 := by
  induction k generalizing xs ys with
  | zero =>
    have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
    have hy : ys = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hx,hy,weave]
  | succ k ih =>
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        simp only [List.length_cons] at h ⊢
        rw [weave,List.cons_merge_cons]
        split
        · obtain ⟨h1,h2⟩ := ih xs (y::ys) (by simp; omega)
          simp only [List.length_cons] at h2
          exact ⟨congrArg (x :: ·) h1,by dsimp only; omega⟩
        · obtain ⟨h1,h2⟩ := ih (x::xs) ys (by simp; omega)
          simp only [List.length_cons] at h2
          exact ⟨congrArg (y :: ·) h1,by dsimp only; omega⟩

open List.MergeSort.Internal
-- At an internal node charge the length pass and a full split pass.
def arrange (le : α → α → Bool) : ℕ → List α → Run (List α)
  | 0, xs => ⟨xs,1⟩
  | _+1, [] => ⟨[],1⟩
  | _+1, [x] => ⟨[x],1⟩
  | k+1, x::y::xs =>
    let zs := x::y::xs
    let halves := splitInTwo ⟨zs,rfl⟩
    let l := arrange le k halves.1.val
    let r := arrange le k halves.2.val
    let m := weave le zs.length l.out r.out
    ⟨m.out,l.cost + r.cost + m.cost + 2*zs.length⟩

theorem arrangeSpec (le : α → α → Bool) (k : ℕ) (xs : List α) (h : xs.length ≤ 2^k) :
    (arrange le k xs).out = xs.mergeSort le ∧
    (arrange le k xs).cost ≤ (4*k+1)*xs.length+1 := by
  induction k generalizing xs with
  | zero =>
    match xs with
    | [] => simp [arrange]
    | [a] => simp [arrange]
    | a::b::t => simp at h
  | succ k ih =>
    match xs with
    | [] => simp [arrange]
    | [a] => simp [arrange]
    | a::b::t =>
      let zs := a::b::t
      let H := splitInTwo ⟨zs,rfl⟩
      have hl : H.1.val.length = (zs.length+1)/2 := H.1.property
      have hr : H.2.val.length = zs.length/2 := H.2.property
      change zs.length ≤ 2^(k+1) at h
      rw [pow_succ] at h
      have hn : 2 ≤ zs.length := by simp [zs]
      obtain ⟨el,cl⟩ := ih H.1.val (by omega)
      obtain ⟨er,cr⟩ := ih H.2.val (by omega)
      have he : H.1.val.length + H.2.val.length = zs.length := by omega
      obtain ⟨em,cm⟩ := weaveSpec le zs.length (arrange le k H.1.val).out
        (arrange le k H.2.val).out (by rw [el,er,List.length_mergeSort,List.length_mergeSort,he])
      rw [el,er,List.length_mergeSort,List.length_mergeSort,he] at cm
      constructor
      · rw [arrange,List.mergeSort]
        exact em.trans (congrArg₂ (fun x y => List.merge x y le) el er)
      · have hb := add_le_add cl cr
        rw [add_add_add_comm,← mul_add,he] at hb
        change (arrange le k H.1.val).cost + (arrange le k H.2.val).cost +
          (weave le zs.length (arrange le k H.1.val).out (arrange le k H.2.val).out).cost +
          2*zs.length ≤ (4*(k+1)+1)*zs.length+1
        rw [el,er] 
        linarith only [hb,cm,hn]

def sortRun {β : Type} [LinearOrder β] (S : Finset VecZ) (f : VecZ → β) :=
  arrange (fun x y => decide (f x ≤ f y)) (Nat.clog 2 S.card) S.toList

theorem sortSpec {β : Type} [LinearOrder β] (S : Finset VecZ) (f : VecZ → β) :
    (sortRun S f).out = sortedByZ S f ∧
    (sortRun S f).cost ≤ (4*Nat.clog 2 S.card+1)*S.card+1 := by
  simpa only [sortRun,sortedByZ,length_toList] using
    arrangeSpec (fun x y => decide (f x ≤ f y)) (Nat.clog 2 S.card) S.toList
      (by rw [length_toList]; exact Nat.le_pow_clog (by decide) _)

end Rectangles.Analysis.Line.Build
