import LatticePrefix
noncomputable section
namespace Rectangles.Analysis.Line
open Finset
open scoped Classical
variable {xs : List VecZ} {P : VecZ → Prop}

def frontZ (P : VecZ → Prop) : List VecZ → ℕ
  | [] => 0
  | x::xs => if P x then frontZ P xs + 1 else 0

def isFront (P : VecZ → Prop) (xs : List VecZ) :=
  xs.Pairwise (fun i j => P j → P i)

theorem frontBounds (P : VecZ → Prop) (xs : List VecZ) :
    frontZ P xs ≤ xs.length := by
  induction xs with
  | nil => simp [frontZ]
  | cons i xs ih => rw [frontZ,List.length_cons]; split <;> omega

theorem frontIndex (h : isFront P xs) (i : ℕ) (hi : i < xs.length) :
    P xs[i] ↔ i < frontZ P xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp h
    rw [frontZ]
    split
    · rename_i hx
      cases i with
      | zero => simp [hx]
      | succ i =>
        rw [List.getElem_cons_succ,Nat.succ_lt_succ_iff]
        exact ih ht i _
    · rename_i hx
      simp only [Nat.not_lt_zero,iff_false]
      intro ha
      apply hx
      cases i with
      | zero => exact ha
      | succ i => exact hl _ (List.getElem_mem _) ha

def splitRank (P : VecZ → Prop) (T : Array VecZ) : ℕ → ℕ → ℕ → ℕ
  | 0,l,_ => l
  | n+1,l,r =>
    if l < r then
      let m := (l+r)/2
      if P (T.getD m (0,0)) then splitRank P T n (m+1) r else splitRank P T n l m
    else l

theorem rankInvariant (h : isFront P xs) {n l r : ℕ}
    (hl : l ≤ frontZ P xs) (hr : frontZ P xs ≤ r) (ht : r ≤ xs.length)
    (hn : r-l < 2^n) :
    splitRank P xs.toArray n l r = frontZ P xs := by
  induction n generalizing l r with
  | zero => simp only [splitRank]; rw [pow_zero] at hn; omega
  | succ n ih =>
    rw [pow_succ] at hn
    rw [splitRank]
    split
    · rename_i he
      have hm : (l+r)/2 < xs.length := by omega
      have hx : xs.toArray.getD ((l+r)/2) (0,0) = xs[(l+r)/2] := by
        simp [Array.getD_eq_getD_getElem?,List.getElem?_eq_getElem hm]
      dsimp only
      rw [hx,frontIndex h _ hm]
      split
      · exact ih (by omega) hr ht (by omega)
      · exact ih hl (by omega) (by omega) (by omega)
    · omega

def binaryRank (P : VecZ → Prop) (T : Array VecZ) :=
  splitRank P T (Nat.clog 2 (T.size+1)) 0 T.size

theorem binaryExact (h : isFront P xs) :
    binaryRank P xs.toArray = frontZ P xs := by
  rw [binaryRank,List.size_toArray]
  exact rankInvariant h (Nat.zero_le _) (frontBounds _ _) le_rfl
    (by simpa only [Nat.sub_zero, Nat.lt_iff_add_one_le] using
      (Nat.le_pow_clog (by decide : 1 < 2) (xs.length+1) : xs.length+1 ≤ _))

def running (f : VecZ → ℂ) : List VecZ → ℂ → List ℂ
  | [],a => [a]
  | i::is,a => a :: running f is (a+f i)

theorem runningSize (f : VecZ → ℂ) (xs : List VecZ) (a : ℂ) :
    (running f xs a).length = xs.length + 1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp [running,ih]

theorem runningSum (f : VecZ → ℂ) (hs : isFront P xs) (hn : xs.Nodup) (a : ℂ) :
    (running f xs a)[frontZ P xs]? = some (a + ∑ i ∈ xs.toFinset.filter P, f i) := by
  induction xs generalizing a with
  | nil => simp [running,frontZ]
  | cons i is ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨h0,h1⟩ := List.nodup_cons.mp hn
    rw [running,frontZ,List.toFinset_cons,filter_insert]
    split
    · rw [List.getElem?_cons_succ,ih ht h1,sum_insert (by simp [h0]),add_assoc]
    · rename_i h
      have hz : is.toFinset.filter P = ∅ := by
        ext j
        simp only [mem_filter,List.mem_toFinset,Finset.notMem_empty,iff_false]
        intro hj
        exact h (hl _ hj.1 hj.2)
      simp [hz]
def sortedByZ {α : Type} [LinearOrder α] (S : Finset VecZ) (f : VecZ → α) :=
  S.toList.mergeSort (fun p q => decide (f p ≤ f q))
theorem sortedProperties {α : Type} [LinearOrder α] (S : Finset VecZ) (f : VecZ → α) :
    (sortedByZ S f).toFinset = S ∧ (sortedByZ S f).Nodup ∧
    (sortedByZ S f).Pairwise (fun i j => f i ≤ f j) := by
  unfold sortedByZ
  refine ⟨?_,(List.mergeSort_perm _ _).symm.nodup S.nodup_toList,?_⟩
  · ext i
    rw [List.mem_toFinset,(List.mergeSort_perm _ _).mem_iff,mem_toList]
  · have hh := List.pairwise_mergeSort (le:=fun i j => decide (f i ≤ f j))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ => le_trans)
      (by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact fun i j => le_total _ _) S.toList
    simpa only [decide_eq_true_eq] using hh

def lastGood (T : Array VecZ) (f : VecZ → ℝ) (s : ℝ) (d : VecZ) :=
  let n := binaryRank (fun p => f p ≤ s) T
  if n = 0 then d else T.getD (n-1) d

theorem lastSpec (S : Finset VecZ) (f : VecZ → ℝ) (s : ℝ) {d : VecZ} (hd : d ∈ S) :
    let q := lastGood (sortedByZ S f).toArray f s d
    q ∈ S ∧ (∀ p ∈ S, f p ≤ s → f p ≤ f q) ∧ (f q ≤ s ∨ q = d) := by
  let ys := sortedByZ S f
  let P := fun p => f p ≤ s
  obtain ⟨he,_,hs⟩ := sortedProperties S f
  have hh : isFront P ys := hs.imp (by intro i j h; exact fun h' => h.trans h')
  have hm (p : VecZ) : p ∈ ys ↔ p ∈ S := by rw [← List.mem_toFinset,show ys.toFinset = S from he]
  let n := frontZ P ys
  have hn : n ≤ ys.length := frontBounds _ _
  have hx (p : VecZ) (hp : p ∈ S) (ht : f p ≤ s) :
      ∃ i : ℕ, ∃ hi : i < ys.length, ys[i] = p ∧ i < n := by
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem ((hm p).mpr hp)
    exact ⟨i,hi,hi',(frontIndex hh i hi).mp (hi'.symm ▸ (show P p from ht))⟩
  have hk : lastGood ys.toArray f s d = if n = 0 then d else ys.toArray.getD (n-1) d := by
    unfold lastGood
    rw [binaryExact hh]
  dsimp only
  rw [hk]
  split
  · rename_i h
    refine ⟨hd,?_,Or.inr rfl⟩
    intro p hp ht
    obtain ⟨i,_,_,hi⟩ := hx p hp ht
    omega
  · rename_i h
    have hu : n-1 < ys.length := by omega
    rw [Array.getD_eq_getD_getElem?,List.getElem?_toArray,List.getElem?_eq_getElem hu,Option.getD_some]
    refine ⟨(hm _).mp (List.getElem_mem _),?_,Or.inl ((frontIndex hh (n-1) hu).mpr (by change n-1 < n; omega))⟩
    intro p hp ht
    obtain ⟨i,hi,hp',hi'⟩ := hx p hp ht
    rw [← hp']
    rcases lt_or_eq_of_le (by omega : i ≤ n-1) with hi''|hi''
    · exact List.pairwise_iff_getElem.mp hs i (n-1) hi hu hi''
    · subst i; exact le_rfl
end Rectangles.Analysis.Line
