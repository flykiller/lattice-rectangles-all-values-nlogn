import FastReadLookup
import FastReadChoice

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

open Calc
variable {b : α → Prop} [∀ x, Decidable (b x)]

def restrict (W : World α) (b : α → Prop) : World (Subtype b) := W.pull Subtype.val

theorem branches (h : Z W.env (fun x ↦ if b x then 1 else 0))
    (hf : Z (W.restrict b).env (fun x ↦ f x.val))
    (hg : Z (W.restrict (fun x ↦ ¬b x)).env (fun x ↦ f x.val)) :
    Z W.env f := by
  obtain ⟨⟨D,hd⟩,d⟩ := realize hf
  obtain ⟨⟨E,he⟩,e⟩ := realize hg
  apply Reads.z
  constructor
  · refine ⟨max D E,?_⟩
    intro x hx
    by_cases hr : b x
    · exact (hd ⟨x,hr⟩ hx).up (Nat.mul_le_mul_right _ (le_max_left _ _))
    · exact (he ⟨x,hr⟩ hx).up (Nat.mul_le_mul_right _ (le_max_right _ _))
  · intro k hk
    obtain ⟨u,L,C,t⟩ := (realize h).build k hk
    obtain ⟨v,R,B,t₁⟩ := d k hk
    obtain ⟨z,S,A,t₂⟩ := e k hk
    refine ⟨u.seq (chooseCode k v z),max (k+1) (max L (max R S)),max C (max B A),?_⟩
    intro x hx a c w m s M hc g hr h₁
    apply (t x (by omega) (by omega) g hr h₁).seq
    rintro r T ht ⟨hv,hs⟩
    have hl := W.keep hk h₁ hs
    by_cases hb : b x
    · simp only [hb,↓reduceIte,Int.cast_one] at hv
      have hy : (T k).val ≠ 0 := by rw [hv,oneVal (Nat.zero_lt_of_lt g.digits.1)]; decide
      apply chooseYes ht (by omega) hy
      intro q hq
      apply (t₁ ⟨x,hb⟩ (by change R ≤ W.N x; omega) (by omega) g hq hl).weaken
      rintro U ⟨he',hs'⟩
      exact ⟨he',hs.chain hs' le_rfl⟩
    · simp only [hb,↓reduceIte,Int.cast_zero] at hv
      have hy : (T k).val = 0 := by rw [hv]; rfl
      apply chooseNo ht (by omega) hy
      intro q hq
      apply (t₂ ⟨x,hb⟩ (by change S ≤ W.N x; omega) (by omega) g hq hl).weaken
      rintro U ⟨he',hs'⟩
      exact ⟨he',hs.chain hs' le_rfl⟩

theorem branchNum (h : Z W.env (fun x ↦ if b x then 1 else 0))
    (hf : Num (W.restrict b).env (fun x ↦ n x.val))
    (hg : Num (W.restrict (fun x ↦ ¬b x)).env (fun x ↦ n x.val)) :
    Num W.env n :=
  branches (f:=fun x ↦ (n x:ℤ)) h hf.val hg.val

end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
