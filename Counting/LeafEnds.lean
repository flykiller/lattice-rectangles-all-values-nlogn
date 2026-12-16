import FastJobCore
import FastFieldCore
import LeafTable
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}

def extendTips (t : Tips) (i : ℕ) := match t with
  | .empty => Tips.one i
  | .one a => Tips.many a i i
  | .many a b _ => Tips.many a b i


theorem tipsStep {S : Finset ℕ} {t : Tips} (h : captures S l t) (hu : ∀ j ∈ S, j < l+i) :
    captures (insert (l+i) S) l (extendTips t i) := by
  cases t with
  | empty => simp [captures,extendTips,show S = ∅ from h]
  | one a =>
    change S = {l+a} at h
    subst S
    have hh := hu (l+a) (by simp)
    change Extremes _ _ _ _
    refine ⟨by simp,by simp,by simp,hh,?_,?_⟩ <;> simp only [mem_insert,mem_singleton] <;> intros <;> omega
  | many a b c =>
    change Extremes S (l+a) (l+b) (l+c) at h
    have hh := hu (l+b) h.next
    have ht := h.lt
    refine (show Extremes _ (l+a) (l+b) (l+i) from
      ⟨mem_insert_of_mem h.lo,mem_insert_of_mem h.next,mem_insert_self ..,ht,?_,?_⟩)
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · omega
      exact ⟨(h.bounds j hj).1,(hu j hj).le⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · omega
      exact h.second j hj

def tipsStepAt (N : ℕ) (k : LeafKey) (j : ℕ) (t : Tips) :=
  if poleDigit N k (j+1) then extendTips t (j+1) else t
def tipsAt (N : ℕ) (k : LeafKey) : ℕ → Tips
  | 0 => .empty
  | j+1 => tipsStepAt N k j (tipsAt N k j)
def tipsTable (N : ℕ) (k : LeafKey) := scan Tips.empty (tipsStepAt N k) (leafM N)

theorem captureAll (N s l n : ℕ) :
    captures (selected N s l n) l (tipsAt N (leafKey N s l) n) := by
  induction n with
  | zero => simp [tipsAt,captures,selected]
  | succ n ih =>
    rw [tipsAt,tipsStepAt]
    split
    · rename_i h
      have he : selected N s l (n+1) = insert (l+(n+1)) (selected N s l n) := by
        ext j
        simp only [selected,mem_filter,mem_Ioc,mem_insert]
        by_cases hj : j = l+(n+1)
        · subst j; rw [Nat.add_sub_cancel_left]; exact iff_of_true ⟨by omega,h⟩ (Or.inl rfl)
        by_cases hp : poleDigit N (leafKey N s l) (j-l) <;> simp [hp,hj]; omega
      rw [he]
      apply tipsStep ih
      intro j hj
      have := (mem_Ioc.mp (mem_filter.mp hj).1).2
      omega
    · rename_i h
      have he : selected N s l (n+1) = selected N s l n := by
        ext j
        simp only [selected,mem_filter,mem_Ioc]
        by_cases hj : j = l+(n+1)
        · subst j; simp [h]
        by_cases hp : poleDigit N (leafKey N s l) (j-l) <;> simp [hp]; omega
      rw [he]; exact ih

def leafNear (N s l n : ℕ) (w p : Bool) :=
  match (tipsTable N (leafKey N s l)).getD n Tips.empty with
  | .empty => 0
  | .one a => targetRow N s w p (l+a)
  | .many a b c => arrayRow N s w p (extract (angle N s) (l+a) (l+b) (l+c))

theorem tipsEq (hn : n ≤ leafM N) (s l : ℕ) (w p : Bool) :
    leafNear N s l n w p = stripValue N s w p (selected N s l n) := by
  have h := captureAll N s l n
  rw [leafNear,tipsTable,scanEq Tips.empty (tipsStepAt N (leafKey N s l)) (tipsAt N (leafKey N s l)) rfl (fun _ => rfl) hn]
  cases he : tipsAt N (leafKey N s l) n with
  | empty => rw [he] at h; simp [show selected N s l n = ∅ from h,stripValue,tryRow]
  | one a => rw [he] at h; simp [show selected N s l n = {l+a} from h,stripValue,tryRow]
  | many a b c => rw [he] at h; rw [stripValue,detectAny (show Extremes _ (l+a) (l+b) (l+c) from h)]

end Rectangles.Analysis.Line
