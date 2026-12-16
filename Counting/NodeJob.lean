import NodeScale
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
variable {d D m a r t : ℕ} {w p : Bool}
abbrev Reader := ℕ → ℕ → Bool → Bool → Job → Values

def precise (N : ℕ) (R : Reader) :=
  ∀ t m w p j i, ‖R t m w p j i - runJob N t m w p j i‖ ≤ stepSize (nodeBits N)

def fixedReader (N : ℕ) : Reader :=
  fun t m w p j i => quant (nodeBits N) (runJob N t m w p j i)

theorem preciseFixed (N : ℕ) : precise N (fixedReader N) := fun _ _ _ _ _ _ => quantBound _ _

def differenceV (N : ℕ) (R : Reader) (d t m l a r : ℕ) (w p : Bool) (C : Child) :=
  let f := R t m w p
  let src := ∑ j ∈ range (jobCount N d C), f (jobAt N a r C j)
  let dst := f (.focused m l r) - f (.focused m l a)
  src - dst

theorem nodeSame (hn : 2 ≤ N) (hm : 0 < m) (he : cellNumber N t m = cellNumber N s m)
    (w p : Bool) (S : Finset ℕ) : nodeValues N t m w p S = nodeValues N s m w p S := by
  have hc : Far.cell N t (uniformPlan N m).J w = Far.cell N s (uniformPlan N m).J w := by
    funext j; simp only [Far.cell,offsetB,← middleEq,sameMiddle hn hm he]
  simp only [nodeValues,hc]

theorem differenceExact (hn : 2 ≤ N) (hm : 0 < m) (ht : cellNumber N t m = cellNumber N s m)
    (hd : leafM N ∣ d) (he : a+d = r) (l : ℕ) (w p : Bool) (C : Child) :
    differenceV N (runJob N) d t m l a r w p C =
      nodeValues N s m w p (feedOf N C t a r).2 - nodeValues N s m w p (cut N s m l a r) := by
  rw [differenceV]
  rw [(feedJobs hd he t m w p C).2,cutJobEq (by omega : a ≤ r)]
  simp only [nodeSame hn hm ht,cut,clusterSame hn hm ht]

theorem differenceBound {R : Reader} (hR : precise N R) (hn : 2 ≤ N) (hd : d ≤ N)
    (t m l a r : ℕ) (w p : Bool) (C : Child) (i : Fin 94) :
    ‖differenceV N R d t m l a r w p C i - differenceV N (runJob N) d t m l a r w p C i‖ ≤
      deltaV N := by
  have hj : jobCount N d C ≤ N := by
    rcases C with _|⟨u,T⟩
    · exact (Nat.div_le_self ..).trans hd
    exact (by omega : 1 ≤ N)
  have he : 0 < stepSize (nodeBits N) := by unfold stepSize; positivity
  simp only [differenceV,Pi.sub_apply,Finset.sum_apply]
  rw [sub_sub_sub_comm,← sum_sub_distrib,sub_sub_sub_comm (R t m w p (.focused m l r) i)]
  refine (norm_sub_le _ _).trans ?_
  have hu : (jobCount N d C:ℝ) ≤ N := by exact_mod_cast hj
  refine (add_le_add ((norm_sum_le _ _).trans (sum_le_sum
    (fun j _ => hR t m w p (jobAt N a r C j) i))) (norm_sub_le _ _ |>.trans
      (add_le_add (hR t m w p (.focused m l r) i) (hR t m w p (.focused m l a) i)))).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,deltaV]
  linarith only [mul_le_mul_of_nonneg_right hu he.le]

end Rectangles.Analysis.Line
