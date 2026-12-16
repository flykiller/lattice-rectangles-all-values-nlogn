import CachedPoint

namespace Rectangles.Analysis.Digits.Cached
open Line Line.Fixed Line.ZTransform Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Cell := ℕ × VecZ
def entry (H : ℕ) (a : Code) : Cell := (a.bound,a.eval H)

-- Entry k represents the sum over b = 1,...,k, without intermediate rounding.
def partialTable (K H : ℕ) (f : ℕ → Code) (n : ℕ) :=
  n.fold (fun i _ (a : Array Cell) =>
    a.push (a.getD i 0 + entry (H+extra K) (f (i+1)))) #[0]

def read (K H : ℕ) (f : ℕ → Code) (a : Array Cell) (n : ℕ) : Code :=
  let v := a.getD n 0
  let c : Code := ⟨v.1,fun B => (combine (List.range n) (fun i => f (i+1))).eval B⟩
  stored c H (ZTransform.shrink (2^extra K) v.2)

variable {K H n : ℕ} {f : ℕ → Code} {v : ℕ → ℂ}

theorem partialTableSpec (K H : ℕ) (f : ℕ → Code) (n : ℕ) :
    (partialTable K H f n).size = n+1 ∧ ∀ i ≤ n, (partialTable K H f n).getD i 0 =
      ∑ b ∈ range i, entry (H+extra K) (f (b+1)) := by
  induction n with
  | zero =>
    refine ⟨rfl,fun i hi => ?_⟩
    rw [show i = 0 by omega,range_zero,sum_empty]
    rfl
  | succ n ih =>
    have he : partialTable K H f (n+1) =
        (partialTable K H f n).push ((partialTable K H f n).getD n 0 + entry (H+extra K) (f (n+1))) := by
      simp only [partialTable,Nat.fold_succ]
    rw [he,Array.size_push,ih.1]
    refine ⟨rfl,fun i hi => ?_⟩
    rw [Array.getD_eq_getD_getElem?,Array.getElem?_push,ih.1]
    split
    · rename_i h
      rw [h,Option.getD_some,sum_range_succ,ih.2 n le_rfl]
    · rw [← Array.getD_eq_getD_getElem?]
      exact ih.2 i (by omega)

noncomputable section

def part (v : ℕ → ℂ) (n : ℕ) := ∑ b ∈ range n, v (b+1)

theorem partSpec (H : ℕ) (h : ∀ i, 0 < i → Good (f i) (v i)) (n : ℕ) :
    let a := ∑ b ∈ range n, entry H (f (b+1))
    ‖part v n‖ ≤ a.1 ∧ ‖unpack H a.2 - part v n‖ ≤ (n:ℝ)*stepSize H := by
  induction n with
  | zero => simp [part,unpackZero]
  | succ n ih =>
    have hh := h (n+1) (by omega)
    simp only [part,sum_range_succ,Prod.fst_add,Prod.snd_add,entry,unpackAdd,
      Nat.cast_add,Nat.cast_one] at *
    refine ⟨(norm_add_le _ _).trans (add_le_add ih.1 hh.bounded),?_⟩
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans ((add_le_add ih.2 (hh.accurate _)).trans_eq (by ring))

theorem readGood (H : ℕ) (h : ∀ i, 0 < i → Good (f i) (v i)) (hn : n ≤ K) :
    Good (read K H f (partialTable K H f K) n) (part v n) := by
  have hc : Good (combine (List.range n) (fun i => f (i+1))) (part v n) := by
    apply summed List.nodup_range (by ext; simp)
    exact fun i _ => h (i+1) (by omega)
  obtain ⟨h1,h2⟩ := partSpec (H+extra K) h n
  simp only [read,(partialTableSpec K H f K).2 n hn]
  apply storedGood
  · exact ⟨h1,hc.accurate⟩
  · rw [shrinkEq H]
    exact rounded H (h2.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
      (small _)).trans (extraStep H K)))

theorem partRange (v : ℕ → ℂ) (n : ℕ) : part v n = ∑ b ∈ Icc 1 n, v b := by
  unfold part
  refine sum_bij' (fun i _ => i+1) (fun i _ => i-1) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · simp only [mem_range,mem_Icc]; intros; omega
  · simp only [mem_range,mem_Icc]; intros; omega
  · intros; rfl
  · simp only [mem_Icc]; intros; omega

theorem interval (v : ℕ → ℂ) (a b : ℕ) (hle : a ≤ b) :
    part v b - part v a = ∑ i ∈ Icc (a+1) b, v i := by
  rw [partRange,partRange,sub_eq_iff_eq_add,add_comm]
  have h : Icc 1 b = Icc 1 a ∪ Icc (a+1) b := by
    ext x; simp only [mem_Icc,mem_union]; omega
  rw [h,sum_union]
  rw [disjoint_left]
  simp only [mem_Icc]; intros; omega

end
end Rectangles.Analysis.Digits.Cached
