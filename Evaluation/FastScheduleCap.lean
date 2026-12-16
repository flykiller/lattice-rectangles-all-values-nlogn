import FastBlockCap
namespace Rectangles.Analysis.Digits.Fast.Machine
open Line Line.Fixed Line.ZTransform Poles Finset Blue Tensor
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
variable {N d e n L A B R : ℕ}

theorem headTerm (hR : 4*N.sqrt ≤ R) (hpos : 1 ≤ R) (ord w : Bool) (d : ℕ) (p : Pair)
    (hp : p ∈ Sparse.support N.sqrt d) :
    (part (Memo.build N) N d ord w constantPart p).bound ≤ R^3 := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hh := (List.mem_filter.mp hi).2
  simp only [Sparse.keep,decide_eq_true_eq,he] at hh
  have h₁ : (Memo.window N (Memo.build N) p.1).bound ≤ R :=
    (windowBound _ _).trans (by omega)
  have h₂ : (if w then num (p.1-p.2) else num 1).bound ≤ R := by
    split <;> simp only [num] <;> omega
  have h₃ : (constantPart ord w d p.1 (p.1+p.2)).bound ≤ R := by
    simp only [constantPart,Digits.first,Digits.second,one_dvd,ite_true]
    split_ifs <;> simp only [divide,sub,add,mul,num,neg,inv,mul_one] <;> omega
  simpa only [part,mul,pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

theorem headCap (hR : 4*N.sqrt ≤ R) (hpos : 1 ≤ R) (hd : d ∈ Ico 1 (4*N.sqrt))
    (ord w : Bool)  :
    (((shelf (Memo.build N) N ord w).getD d empty).head).bound ≤ R^5 := by
  let l := Sparse.support N.sqrt d
  let f := part (Memo.build N) N d ord w constantPart
  let g := part (Memo.build N) N d ord w variablePart
  let a := gather d l f g
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  have he : ((shelf (Memo.build N) N ord w).getD d empty).head =
      Cached.save (magnitude N) (fixed l.length a) := by
    simp only [shelf,Machine.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,
      Option.getD_some,ite_eq_right (show d ≠ 0 by omega)]
    rfl
  have hx : l.length ≤ R^2 := by
    unfold l Sparse.support
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [Sparse.countKeys,pow_two]
    exact Nat.mul_le_mul hR ((Nat.div_le_self _ _).trans hR)
  rw [he,show fixed l.length a = _ from (gatherSpec d l f g).2.2.1]
  change (List.map (fun p => (f p).bound) l).sum ≤ R^5
  exact (sumCap _ _ (R^3) (fun p hp => headTerm hR hpos ord w d p hp)).trans
    ((Nat.mul_le_mul_right _ hx).trans_eq (by ring))


theorem countCap (hd : d ∈ Ico 1 (4*N.sqrt)) : Cap (factors d).length (precision N+3) := by
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range]
  have := sizeCap N
  have := (mem_Ico.mp hd).2
  omega

theorem scheduleCap (hd : d ∈ Ico 1 (4*N.sqrt)) (ord w : Bool) (H : ℕ) (u : U d) :
    let r := (shelf (Memo.build N) N ord w).getD d empty
    let c := coeffs N ord w
    Cap (schedule r c d H u).bound (11*(precision N+3)+3) := by
  intro r c
  let L := precision N+3
  have hr : 8*N.sqrt ≤ 2^L := sizeCap N
  have ht : 1 ≤ 2^L := Nat.one_le_two_pow
  have ha : Cap r.head.bound (5*L) := by
    unfold Cap
    rw [mul_comm,pow_mul]
    exact headCap (by omega : 4*N.sqrt ≤ 2^L) ht hd ord w
  have hb (e : ℕ) (he : e ∈ factors d) : (dispatch r c d H e u).bound ≤ 2^(10*L+2) := by
    have hu := (of_decide_eq_true (List.mem_filter.mp he).2).1
    rw [← prepareEq (by omega : 0 < e)]
    exact blockCap hd (by rw [← factorsEq (mem_Ico.mp hd).1]; exact List.mem_toFinset.mpr he) ord w H
  have hsum := sumCap (factors d) (fun e => (dispatch r c d H e u).bound) _ hb
  have hm := (countCap hd).times (show Cap (2^(10*L+2)) (10*L+2) from le_rfl)
  simp only [schedule,add,combine,List.map_map,Function.comp_def]
  exact (ha.plus (show Cap _ (precision N+3+(10*L+2)) from Nat.le_trans hsum hm)).enlarge (j:=11*L+3) (by unfold L; omega)

end Rectangles.Analysis.Digits.Fast.Machine
