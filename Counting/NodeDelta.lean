import NodeJob
import NodeCost
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree Polynomial
open scoped Classical
variable {N s l i n b m a r d t : ℕ} {w p : Bool} {S T : Finset ℕ} {A : Stack}

theorem approxNodeBound (hN : 2 ≤ N) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hh : T ⊆ S) (hu : ∀ i ∈ S, i ≤ N.sqrt) (hf : S \ T ⊆ kept N s m S) (w p : Bool)
    {x : Values} (hx : ∀ j, ‖x j - (nodeValues N s m w p S - nodeValues N s m w p T) j‖ ≤ deltaV N) :
    accurate N s w p (S \ T) [(m,storeV N x)] := by
  obtain ⟨⟨hj,hp,hd,hj'⟩,hc⟩ := allowance hN s hm hk w
  rw [accurate,stackEval,stackEval,add_zero]
  let U := S \ T
  let J := (uniformPlan N m).J
  let P := polyPart N s J w (wt N p) U
  have ha := (partBound N s w p hj hp hd hj' S _ hu hf).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))
  simp only [nodeValues,← sum_sdiff_eq_sub hh] at hx
  by_cases h : U = ∅
  · have hh' : S \ T = ∅ := h
    simp only [hh',sum_empty] at hx
    rw [storeEmpty hx,eval_zero,hh']
    simp
  have he := (storeVError hx (z := (localX N s J : ℂ))
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using localInside N s J)).trans (coeffBudget hN s)
  have hc' : (1:ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.eval (localX N s J:ℂ)) _).trans ?_
  rw [wideTol,add_div,mul_add,add_comm]
  exact add_le_add ha (he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he) hc'))

theorem approxInsert (hn : 2 ≤ N) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hl : l ≤ a) (hr : r ≤ N.sqrt) (hw : r-l ≤ 2*rad N*m)
    (hs : S ⊆ Ioc a r) (ht : cut N s m l a r ⊆ S)
    {x : Values} (hx : ∀ j, ‖x j - (nodeValues N s m w p S - nodeValues N s m w p (cut N s m l a r)) j‖ ≤ deltaV N)
    (ha : accurate N s w p (Ioc a r \ S) A) :
    accurate N s w p (newFar N s m l a r) (A ++ [(m,storeV N x)]) := by
  let U := cut N s m l a r
  have hf : S \ U ⊆ kept N s m S := by
    intro i hi
    obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
    have hu := hs hi
    refine mem_filter.mpr ⟨hi,?_⟩
    by_contra h
    have hv : i ∈ Ioc l r := mem_Ioc.mpr ⟨hl.trans_lt (mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2⟩
    have he : i ∈ rest N s m l r := mem_sdiff.mpr ⟨hv,fun h' => h (mem_filter.mp h').2⟩
    exact hx (mem_inter.mpr ⟨clusterCover hm hk hw s he,hu⟩)
  have he : newFar N s m l a r = (Ioc a r \ S) ∪ (S \ U) := by
    ext i
    change i ∈ Ioc a r \ cluster N s m l r ↔ _
    have hv := @hs i
    have hx2 := @ht i
    simp only [U,cut,mem_sdiff,mem_union,mem_inter] at hx2 ⊢
    tauto
  rw [he]
  exact accAdd ha (approxNodeBound hn hm hk ht (fun i hi => (mem_Ioc.mp (hs hi)).2.trans hr) hf w p hx)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1) (appendEval ..)

end Rectangles.Analysis.Line
