import MemoCost

namespace Rectangles.Analysis.Digits.Fast
open Poles Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {A : Type} [AddCommMonoid A]

structure Bins (A : Type) where
  fixed : A
  cells : Array A
  ticks : ℕ

def slot (d : ℕ) (p : Pair) : ℕ := (if d ∣ p.1 then p.1+p.2 else p.1) % d

def push (d : ℕ) (f g : Pair → A) (s : Bins A) (p : Pair) : Bins A :=
  let k := slot d p
  let a := s.cells
  ⟨s.fixed+f p,a.setIfInBounds k (a.getD k 0 + g p),s.ticks+1⟩

def fill (d : ℕ) (l : List Pair) (f g : Pair → A) : Bins A :=
  l.foldl (push d f g) ⟨0,Array.replicate d 0,0⟩

theorem foldSpec (d : ℕ) (l : List Pair) (f g : Pair → A) (s : Bins A) :
    let b := l.foldl (push d f g) s
    b.cells.size = s.cells.size ∧ b.ticks = s.ticks + l.length ∧
    b.fixed = s.fixed + (l.map f).sum ∧
    ∀ k < s.cells.size, b.cells.getD k 0 =
      s.cells.getD k 0 + (l.map (fun p => if slot d p = k then g p else 0)).sum := by
  induction l generalizing s with
  | nil => simp
  | cons p l ih =>
    obtain ⟨hs,ht,hf,hr⟩ := ih (push d f g s p)
    simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons]
    refine ⟨hs.trans Array.size_setIfInBounds,?_,?_,?_⟩
    · rw [ht]; simp only [push]; omega
    · rw [hf]; simp only [push,add_assoc]
    · intro k hk
      rw [hr k (by simpa only [push,Array.size_setIfInBounds] using hk),← add_assoc]
      congr 1
      simp only [push,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
      by_cases h : slot d p = k
      · simp [h,hk]
      · simp [h]

theorem fillSpec (d : ℕ) (l : List Pair) (f g : Pair → A) :
    let b := fill d l f g
    b.cells.size = d ∧ b.ticks = l.length ∧ b.fixed = (l.map f).sum ∧
    ∀ k < d, b.cells.getD k 0 = (l.map (fun p => if slot d p = k then g p else 0)).sum := by
  obtain ⟨hs,ht,hf,hr⟩ := foldSpec d l f g ⟨0,Array.replicate d 0,0⟩
  refine ⟨hs.trans Array.size_replicate,ht.trans (zero_add _),hf.trans (zero_add _),?_⟩
  intro k hk
  simpa [fill,Array.getD_eq_getD_getElem?,Array.getElem?_replicate,hk] using
    hr k (by simpa using hk)

noncomputable section
open scoped Classical
variable {N d : ℕ}

def bins (N d : ℕ) (ord w : Bool) :=
  fill d (Sparse.support N.sqrt d)
    (fun p => scalar (weights N) N.sqrt w p * fixedTerm ord w d p.1 (p.1+p.2))
    (fun p => scalar (weights N) N.sqrt w p * multiplier ord w d p.1 (p.1+p.2))

theorem binsSpec (N : ℕ) (hd : 0 < d) (ord w : Bool) :
    let b := bins N d ord w
    b.cells.size = d ∧ b.ticks = (Sparse.support N.sqrt d).length ∧
    b.fixed = fixedSum ord N.sqrt (weights N) w d ∧
    ∀ k < d, b.cells.getD k 0 = Poles.bucket ord N.sqrt (weights N) w d k := by
  unfold bins
  obtain ⟨hs,ht,hf,hr⟩ := fillSpec d (Sparse.support N.sqrt d)
    (fun p => scalar (weights N) N.sqrt w p * fixedTerm ord w d p.1 (p.1+p.2))
    (fun p => scalar (weights N) N.sqrt w p * multiplier ord w d p.1 (p.1+p.2))
  refine ⟨hs,ht,?_,fun k hk => ?_⟩
  · rw [hf,fixedSum,← Sparse.supportEq _ hd,List.sum_toFinset _ (Sparse.nodup _ _)]
  · rw [hr k hk,Poles.bucket,sum_filter,← Sparse.supportEq _ hd,
        List.sum_toFinset _ (Sparse.nodup _ _)]
    rfl

def updates (N : ℕ) :=
  ∑ ord : Bool, ∑ w : Bool, ∑ d ∈ Ico 1 (4*N.sqrt), (bins N d ord w).ticks

theorem updatesBound (hn : 2 ≤ N) : (updates N : ℝ) ≤ 512*N*Real.log N := by
  have he (ord w : Bool) :
      ∑ d ∈ Ico 1 (4*N.sqrt), (bins N d ord w).ticks ≤ Sparse.visits N.sqrt := by
    refine le_trans (b := ∑ d ∈ Ico 1 (4*N.sqrt), (Sparse.keys N.sqrt d).length)
      (sum_le_sum (fun d hd => ?_)) ?_
    · exact (binsSpec N (mem_Ico.mp hd).1 ord w).2.1.le.trans (Sparse.rowBound N d).1
    · exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_range.mpr (mem_Ico.mp hd).2)
        (fun _ _ _ => Nat.zero_le _)
  have hh : updates N ≤ 4*Sparse.visits N.sqrt := by
    refine (sum_le_sum (fun i _ => sum_le_sum (fun j _ => he i j))).trans_eq ?_
    simp only [sum_const,card_univ,Fintype.card_bool,smul_eq_mul]
    ring
  refine (Nat.cast_le.mpr hh).trans ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (Sparse.logBound hn) (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end
end Rectangles.Analysis.Digits.Fast
