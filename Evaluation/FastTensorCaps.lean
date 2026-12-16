import FastTensorGroup
namespace Rectangles.Analysis.Digits.Fast.Tensor
open Line Line.Fixed Line.ZTransform Poles Finset Blue
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open Machine
variable {N d e R : ℕ}

theorem sumCap {α : Type} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ i ∈ l, f i ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm _ M]
    exact Nat.add_le_add (h i List.mem_cons_self) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

theorem windowBound (N a : ℕ) : (Memo.window N (Memo.build N) a).bound ≤ N.sqrt := by
  rw [Memo.windowEq]
  let f := fun i => if a ≤ N.sqrt+i then win N i else num 0
  change ((List.range N.sqrt).map (fun i => (f i).bound)).sum ≤ N.sqrt
  refine (sumCap _ _ 1 ?_).trans (by simp)
  intro i _
  unfold f
  split <;> simp [win,num]

theorem termBound (hR : 4*N.sqrt ≤ R) (hpos : 1 ≤ R) (ord w : Bool) (d : ℕ) (p : Pair)
    (hp : p ∈ Sparse.support N.sqrt d) :
    (part (Memo.build N) N d ord w variablePart p).bound ≤ R^3 := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hh := (List.mem_filter.mp hi).2
  simp only [Sparse.keep,decide_eq_true_eq,he] at hh
  have h₁ : (Memo.window N (Memo.build N) p.1).bound ≤ R :=
    (windowBound _ _).trans (by omega)
  have h₂ : (if w then num (p.1-p.2) else num 1).bound ≤ R := by
    split <;> simp only [num] <;> omega
  have h₃ : (variablePart ord w d p.1 (p.1+p.2)).bound ≤ R := by
    unfold variablePart
    split_ifs <;> simp only [divide,mul,num,neg,inv,mul_one] <;> omega
  simpa only [part,mul,pow_succ,pow_zero,one_mul] using Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃

theorem rowCap (hR : 4*N.sqrt ≤ R) (hpos : 1 ≤ R) (hd : d ∈ Ico 1 (4*N.sqrt))
    (ord w : Bool) (k : ℕ) (hk : k < d) :
    (atKey ((shelf (Memo.build N) N ord w).getD d empty) k).bound ≤ R^5 := by
  let l := Sparse.support N.sqrt d
  let f := part (Memo.build N) N d ord w constantPart
  let g := part (Memo.build N) N d ord w variablePart
  let a := gather d l f g
  obtain ⟨hl,hu⟩ := mem_Ico.mp hd
  have he : atKey ((shelf (Memo.build N) N ord w).getD d empty) k =
      Cached.save (magnitude N) (cell l.length a k) := by
    simp only [shelf,atKey,Machine.row,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,
      Option.getD_some,ite_eq_right (show d ≠ 0 by omega),dite_eq_left hk]
    rfl
  have hx : l.length ≤ R^2 := by
    unfold l Sparse.support
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [Sparse.countKeys,pow_two]
    exact Nat.mul_le_mul hR ((Nat.div_le_self _ _).trans hR)
  rw [he,show cell l.length a k = _ from (gatherSpec d l f g).2.2.2 k hk]
  change (List.map (fun p => (if Fast.slot d p = k then g p else num 0).bound) l).sum ≤ R^5
  refine (sumCap _ _ (R^3) ?_).trans ((Nat.mul_le_mul_right _ hx).trans_eq (by ring))
  intro p hp
  split
  · exact termBound hR hpos ord w d p hp
  · exact Nat.zero_le _

theorem kernelCap (he : 1 < e) (hu : e < 4*N.sqrt) (hR : 8*N.sqrt ≤ R)
    (ord w : Bool) (u : U e) : (Machine.kernel (coeffs N ord w) u).bound ≤ R^2 := by
  have hv : (u : ZMod e).val < e := valBound (by omega) u
  have hc : Nat.Coprime (u : ZMod e).val e := valCoprime u
  simp only [Machine.kernel,coeffs,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left hu,
    dite_eq_left hv,Option.getD_some,ite_eq_left (And.intro he hc),Cached.save,Cached.stored]
  split <;> simp only [momentAt,geomAt,mul,inv,Digits.phase,one_mul,pow_two]
  · exact Nat.mul_le_mul (by omega) (by omega)
  · exact le_trans (show 2*e ≤ R by omega) (Nat.le_mul_of_pos_right _ (by omega))

theorem totalBound (he : 0 < e) (a : U e → Code) (M : ℕ) (h : ∀ u, (a u).bound ≤ M) :
    total a ≤ e*M := by
  let : NeZero e := ⟨he.ne'⟩
  refine (sumCap _ _ M (fun u _ => h u)).trans (Nat.mul_le_mul_right M ?_)
  rw [← List.toFinset_card_of_nodup (unitNodup _),unitsEq he,units,dite_eq_left he,card_univ,
    ZMod.card_units_eq_totient]
  exact Nat.totient_le _

end Rectangles.Analysis.Digits.Fast.Tensor
