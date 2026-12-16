import BlockBits
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Real Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s l i n b : ℕ}
open Polynomial
variable {m a r : ℕ} {w p : Bool} {S T : Finset ℕ} {A B : Stack}

def accurate (N s : ℕ) (w p : Bool) (S : Finset ℕ) (A : Stack) :=
  ‖stackEval N s A - ∑ i ∈ S, targetRow N s w p i‖ ≤ S.card*(wideTol N s/N.sqrt)

theorem accEmpty (N s : ℕ) (w p : Bool) : accurate N s w p ∅ [] := by
  simp [accurate,stackEval]

theorem accAdd (ha : accurate N s w p S A) (hb : accurate N s w p T B)
    (hd : Disjoint S T) {C : Stack} (he : stackEval N s C = stackEval N s A + stackEval N s B) :
    accurate N s w p (S ∪ T) C := by
  rw [accurate,he,sum_union hd,add_sub_add_comm,card_union_of_disjoint hd,Nat.cast_add,add_mul]
  exact norm_add_le_of_le ha hb

theorem mergeEval (N s : ℕ) (h : A.map Prod.fst = B.map Prod.fst) :
    (mergeStack A B).map Prod.fst = A.map Prod.fst ∧
    stackEval N s (mergeStack A B) = stackEval N s A + stackEval N s B := by
  induction A generalizing B with
  | nil => simp at h; simp [h,mergeStack,stackEval]
  | cons x xs ih =>
    cases B with
    | nil => simp at h
    | cons y ys =>
      obtain ⟨d,P⟩ := x
      obtain ⟨e,Q⟩ := y
      simp only [List.map_cons,List.cons.injEq] at h
      obtain ⟨rfl,hh⟩ := h
      obtain ⟨hu,hv⟩ := ih hh
      simp only [mergeStack,List.map_cons,stackEval,hu,hv,eval_add]
      exact ⟨trivial,by ring⟩

theorem appendEval (N s : ℕ) (A B : Stack) :
    stackEval N s (A++B) = stackEval N s A + stackEval N s B := by
  induction A with
  | nil => simp [stackEval]
  | cons x xs ih => obtain ⟨d,P⟩ := x; simp [stackEval,ih,add_assoc]

def nodeValues (N s m : ℕ) (w p : Bool) (S : Finset ℕ) :=
  ∑ i ∈ S, wt N p i • (Far.cell N s (uniformPlan N m).J w i ∘ Wide.fixed)

def correction (N s m : ℕ) (w p : Bool) (S T : Finset ℕ) : Stack :=
  [(m,storedPoly N (Lagrange.interpolate univ Wide.fixed (nodeValues N s m w p S - nodeValues N s m w p T)))]

theorem correctionBound (hN : 2 ≤ N) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hh : T ⊆ S) (hu : ∀ i ∈ S, i ≤ N.sqrt) (hf : S \ T ⊆ kept N s m S) (w p : Bool) :
    accurate N s w p (S \ T) (correction N s m w p S T) := by
  obtain ⟨⟨hj,hp,hd,hj'⟩,hc⟩ := allowance hN s hm hk w
  rw [accurate,correction,stackEval,stackEval,add_zero,nodeValues,nodeValues,← sum_sdiff_eq_sub hh]
  let U := S \ T
  let J := (uniformPlan N m).J
  let P := polyPart N s J w (wt N p) U
  have ha := (partBound N s w p hj hp hd hj' S _ hu hf).trans
    (mul_le_mul_of_nonneg_left hc (by positivity))
  change ‖(storedPoly N P).eval _ - _‖ ≤ _
  by_cases h : U = ∅
  · have he : P = 0 := by simp [P,polyPart,h]
    rw [he,storedZero,eval_zero]
    change ‖0 - ∑ i ∈ U, targetRow N s w p i‖ ≤ (U.card:ℝ)*_
    simp [h]
  have hg : P.natDegree < 94 := by
    by_cases hz : P = 0
    · simp [hz]
    apply (natDegree_lt_iff_degree_lt hz).mpr
    simpa [P,polyPart] using Lagrange.degree_interpolate_lt
      (∑ i ∈ U,wt N p i • (Far.cell N s J w i ∘ Wide.fixed)) (s := univ) Wide.distinct.injOn
  have he := (storedError N hg (z := (localX N s J : ℂ))
    (by simpa [Complex.norm_real,Real.norm_eq_abs] using localInside N s J)).trans (coeffBudget hN s)
  have hc' : (1:ℝ) ≤ U.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (P.eval (localX N s J:ℂ)) _).trans ?_
  rw [wideTol,add_div,mul_add,add_comm]
  exact add_le_add ha (he.trans (le_mul_of_one_le_left ((norm_nonneg _).trans he) hc'))

def cut (N s m l a r : ℕ) := cluster N s m l r ∩ Ioc a r

theorem insertBound (hn : 2 ≤ N) (hm : 0 < m) (hk : m ≤ 2*N.sqrt)
    (hl : l ≤ a) (hr : r ≤ N.sqrt) (hw : r-l ≤ 2*rad N*m)
    (hs : S ⊆ Ioc a r) (ht : cut N s m l a r ⊆ S)
    (ha : accurate N s w p (Ioc a r \ S) A) :
    accurate N s w p (newFar N s m l a r) (A ++ correction N s m w p S (cut N s m l a r)) := by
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
    have hx := @ht i
    simp only [U,cut,mem_sdiff,mem_union,mem_inter] at hx ⊢
    tauto
  rw [he]
  exact accAdd ha (correctionBound hn hm hk ht (fun i hi => (mem_Ioc.mp (hs hi)).2.trans hr) hf w p)
    (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1) (appendEval ..)

end Rectangles.Analysis.Line
