import SampleClip
noncomputable section
namespace Rectangles.Analysis.Line.Nodal
open Finset
open scoped Classical
variable {N : ℕ} {u : ℝ} {C : ChartZ}

def counts (f : VecZ → Bool) (xs : List VecZ) :=
  xs.scanl (fun n p => if f p then n+1 else n) (0:ℕ)

theorem readCount (f : VecZ → Bool) {xs : List VecZ} {P : VecZ → Prop}
    (h : isFront P xs) (n : ℕ) :
    (xs.scanl (fun a p => if f p then a+1 else a) n)[frontZ P xs]? =
    some (n+frontZ P (xs.filter f)) := by
  induction xs generalizing n with
  | nil => simp [frontZ]
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp h
    by_cases hx : P x
    · cases hf : f x <;> simp [List.scanl_cons,frontZ,hx,hf,ih ht,Nat.add_assoc,Nat.add_comm 1]
    · have hz : frontZ P (xs.filter f) = 0 := by
        cases hh : xs.filter f with
        | nil => rfl
        | cons p ps =>
          have hm : p ∈ xs.filter f := by rw [hh]; simp
          have hp : ¬P p := fun hp => hx (hl _ (List.mem_filter.mp hm).1 hp)
          rw [frontZ,ite_eq_right hp]
      cases hf : f x <;> simp [List.scanl_cons,frontZ,hx,hf,hz]

def countRank (f : VecZ → Bool) (xs : List VecZ) (k : ℕ) := (counts f xs).toArray.getD k 0
theorem countRankEq (f : VecZ → Bool) {xs : List VecZ} {P : VecZ → Prop}
    (h : isFront P xs) :
    countRank f xs (binaryRank P xs.toArray) = binaryRank P (xs.filter f).toArray := by
  rw [countRank,counts,binaryExact h,binaryExact (List.Pairwise.filter f h),
    Array.getD_eq_getD_getElem?,List.getElem?_toArray,readCount f h]
  simp

def mark (F : FrameZ) (i : VecZ) := decide (¬ F.keep i)
def rankTips (C : ChartZ) (F : FrameZ) :=
  let s := C.s
  let c := orderCode s.A s.B s.a s.b
  let xs := permZ s.A s.B c
  let T := (reservedList s.A s.B c F).toArray
  let rank := fun e => countRank (mark F) xs (binaryRank (fun i => projZ s.a s.b i ≤ e) xs.toArray)
  window (rank s.l) (rank s.r) (fun k => idx C (T.getD k (0,0)))

theorem rankTipsEq (C : ChartZ) (F : FrameZ) : rankTips C F = boxTips C F := by
  let s := C.s
  have hf (e : ℤ) : isFront (fun i => projZ s.a s.b i ≤ e)
      (permZ s.A s.B (orderCode s.A s.B s.a s.b)) :=
    (projectionSorted _ _ _ _).imp (by intro i j h; exact fun h' => h.trans h')
  dsimp only [rankTips,boxTips]
  rw [countRankEq _ (hf s.l),countRankEq _ (hf s.r)]
  rfl

theorem rankStorage (A B : ℕ) (c : OrderCode) (F : FrameZ) :
    (counts (mark F) (permZ A B c)).toArray.size + (reservedList A B c F).toArray.size ≤
    2*(gridBox A B).card + 1 := by
  rw [counts,reservedList,List.size_toArray,List.size_toArray,List.length_scanl,← permLength A B c]
  have h := List.length_filter_le (mark F) (permZ A B c)
  unfold mark at h
  omega
end Rectangles.Analysis.Line.Nodal
