import SieveScan
import SieveCost
import Growth

namespace Rectangles.FastSieve
open Finset Sieve Analysis

variable {N k p i : ℕ} {w : Bool} {ps : List ℕ} {f : Estimates}

theorem rawCap (hi : 0 < i) (h : i ≤ N) (w : Bool) : raw w i ≤ (N:ℤ)^4 := by
  let L := (pairs i).toFinset
  have hc : L.card ≤ N*N := by
    have hs : L ⊆ Icc 1 N ×ˢ Icc 1 N := by
      intro v hv
      have := (memPairs i v).mp (List.mem_toFinset.mp hv)
      simp only [mem_product,mem_Icc]
      omega
    simpa [card_product,Nat.card_Icc] using card_le_card hs
  have hs : (Counts.shapes i).card ≤ L.card*N := by
    let proj (t : Pair × Pair) := (t.1,t.2.1)
    have ht : (Counts.shapes i).card ≤ (L ×ˢ Icc 1 N).card := by
      refine card_le_card_of_injOn proj ?_ ?_
      · intro t h₁
        obtain ⟨hl,hr⟩ := mem_product.mp (mem_filter.mp h₁).1
        have := (memPairs _ _).mp (List.mem_toFinset.mp hr)
        change (t.1,t.2.1) ∈ L ×ˢ Icc 1 N
        exact mem_product.mpr ⟨hl,mem_Icc.mpr ⟨by omega,by omega⟩⟩
      · intro t h₁ u h₂ he
        have hv : Counts.enc t = Counts.enc u :=
          congrArg (fun x : Pair × ℕ => (⟨x.1.1*x.2,x.1.1,x.1.2⟩ : Counts.Entry)) he
        exact (Counts.encFacts t h₁).2.symm.trans ((congrArg (Counts.unc i) hv).trans
          (Counts.encFacts u h₂).2)
    simpa [card_product,Nat.card_Icc] using ht
  have he : raw w i = ∑ t ∈ Counts.shapes i, kernel w i t.1 t.2 := by
    rw [raw,Counts.bothSum,Counts.shapes,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    unfold kernel
    split <;> rfl
  have hk (t : Pair × Pair) : kernel w i t.1 t.2 ≤ (N:ℤ) := by
    unfold kernel
    split
    · rename_i he
      have hg : gap t.1 t.2 ≤ i :=
        (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)).trans
          ((Nat.le_add_right _ _).trans_eq he)
      split <;> omega
    · omega
  rw [he]
  calc
    _ ≤ ∑ _t ∈ Counts.shapes i, (N:ℤ) := sum_le_sum (fun t _ => hk t)
    _ = (↑((Counts.shapes i).card*N) : ℤ) := by simp
    _ ≤ _ := by
      have hu := Nat.mul_le_mul_right N (hs.trans (Nat.mul_le_mul_right N hc))
      rw [show N*N*N*N=N^4 by ring] at hu
      exact_mod_cast hu

theorem primitivePos (N : ℕ) (w : Bool) (i : ℕ) : 0 ≤ primitive N w i := by
  simp only [primitive,Counts.totalSum _ _ (uniquePairs N)]
  refine sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => ?_))
  unfold prim kernel
  split_ifs <;> omega

theorem residual (N : ℕ) (w : Bool) (ps : List ℕ) (i t : ℕ) :
    0 ≤ conv t w ps (primitive N w) i ∧
    conv t w ps (primitive N w) i ≤ conv t w [] (primitive N w) i := by
  induction t with
  | zero => simp [conv]
  | succ t ih =>
    have hv : 0 ≤ factor w (i/(t+1)) * primitive N w (t+1) :=
      mul_nonneg (by unfold factor; split <;> positivity) (primitivePos _ _ _)
    rw [conv,conv]
    simp only [term,show clearOf [] (i/(t+1)) = true by rfl,and_true]
    split_ifs <;> omega

def valid (ps : List ℕ) := ps.Nodup ∧ ∀ p ∈ ps, Sieve.Prime p

def bounded (N : ℕ) (x : ℤ) := 0 ≤ x ∧ x ≤ (N:ℤ)^5

theorem stageBound (hf : exactInput N f) (w : Bool) (hp : valid ps)
    (hi : 0 < i) (h : i ≤ N) : bounded N (run N w (f w) ps i) := by
  rw [invariant N w (primitive N w) (f w) ps
    (fun j hj hN => (hf _ j hj hN).trans (convolution N _ _ hj hN)) hp.1 hp.2 i hi h]
  obtain ⟨a,b⟩ := residual N w ps i N
  rw [← convolution N i w hi h] at b
  exact ⟨a,b.trans ((rawCap hi h w).trans (pow_le_pow_right₀ (by omega) (by decide)))⟩

theorem primitiveBound (hi : 0 < i) (h : i ≤ N) (w : Bool) :
    bounded N (primitive N w i) := by
  rw [← primitiveCorrect N w i hi h]
  exact stageBound (f := raw) (fun _ _ _ _ => rfl) w
    ⟨List.Pairwise.filter isPrime List.nodup_range,
      fun q hq => (primeSpec _).mp (List.mem_filter.mp hq).2⟩ hi h

-- A trace predicate for every multiplication and subtraction in the actual loop.
def safeLower (N p : ℕ) (c : ℤ) : ℕ → Meter ℤ → Prop
  | 0, _ => True
  | k+1, s =>
    let j := p*(k+1)
    let v := c*read s (k+1)
    let z := read s j - v
    k+1 < j ∧ j ≤ N ∧ j < s.data.size ∧
    bounded N (read s (k+1)) ∧ bounded N (read s j) ∧
    bounded N v ∧ bounded N z ∧
    safeLower N p c k ⟨s.data.setIfInBounds j z,s.ticks+1⟩

-- The two bounds on the old column and on the next column imply the
-- product bound even though the multiplier in the second column is p.
theorem safeLoop {c : ℤ} {s : Meter ℤ}
    (hp : 1 < p) (hc : 0 ≤ c) (hk : p*k ≤ N) (hs : s.data.size = N+1)
    (old : ∀ i, 0 < i → i ≤ p*k → bounded N (read s i))
    (next : ∀ i, 0 < i → i ≤ k → 0 ≤ read s (p*i) - c*read s i) :
    safeLower N p c k s := by
  induction k generalizing s with
  | zero => trivial
  | succ k ih =>
    have lt : k+1 < p*(k+1) := by simpa using Nat.mul_lt_mul_of_pos_right hp (Nat.succ_pos k)
    have a := old (k+1) (by omega) lt.le
    have b := old _ (by omega) (le_refl (p*(k+1)))
    have hv := mul_nonneg hc a.1
    have hz := next (k+1) (by omega) le_rfl
    have hh : p*k < p*(k+1) := by rw [Nat.mul_succ]; omega
    let j := p*(k+1)
    let s' : Meter ℤ := ⟨s.data.setIfInBounds j (read s j-c*read s (k+1)),s.ticks+1⟩
    have e (i : ℕ) (hi : i ≤ p*k) : read s' i = read s i := by
      have ne : j ≠ i := by unfold j; omega
      simp only [read,s',Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds,ite_eq_right ne]
    rw [safeLower]
    refine ⟨lt,hk,by omega,a,b,⟨hv,by unfold bounded at b; omega⟩,
      ⟨hz,by unfold bounded at b; omega⟩,?_⟩
    apply ih (s := s') (by omega) (Array.size_setIfInBounds.trans hs)
    · intro i hi hu
      rw [e i hu]
      exact old i hi (by omega)
    · intro i hi hu
      have h := Nat.mul_le_mul_left p hu
      rw [e _ h,e i ((Nat.le_mul_of_pos_left i (by omega : 0 < p)).trans h)]
      exact next i hi (by omega)


def initial (N : ℕ) (u : Table) :=
  Array.ofFn fun i : Fin (N+1) => if i.val = 0 then 0 else u i.val

def safeColumn (N : ℕ) (w : Bool) (u : Table) :=
  ∀ (l : List ℕ) p r, (plan N N).rev = l ++ p::r →
    let s := invert N w l (initial N u)
    1 < p ∧ p ≤ N ∧ safeLower N p (factor w p) (N/p) ⟨s.data,s.ticks+1⟩

theorem everySweep (hf : exactInput N f) (w : Bool) : safeColumn N w (f w) := by
  intro l p r he
  rw [(planSpec N N le_rfl).2.1] at he
  have eq := congrArg List.reverse he
  simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons,List.append_assoc,
    List.singleton_append] at eq
  have nd : (primes N).Nodup := List.Pairwise.filter isPrime List.nodup_range
  rw [eq] at nd
  have mem (q) (hq : q ∈ p::l.reverse) : q ∈ primes N := by
    rw [eq]; exact List.mem_append_right _ hq
  have vp : valid (p::l.reverse) :=
    ⟨(List.nodup_append.mp nd).2.1,fun q hq =>
      (primeSpec q).mp (List.mem_filter.mp (mem _ hq)).2⟩
  have vl : valid l.reverse :=
    ⟨(List.nodup_cons.mp vp.1).2,fun q hq => vp.2 q (by simp [hq])⟩
  have hp := (vp.2 p (by simp)).1
  have pu := List.mem_range.mp (List.mem_filter.mp (mem p (by simp))).1
  have h0 : 0 < p := by omega
  have ha : stores N ⟨initial N (f w),0⟩ (f w) := by
    refine ⟨Array.size_ofFn,fun j hj hN => ?_⟩
    simp [read,initial,Array.getD_eq_getD_getElem?,show j < N+1 by omega,show j ≠ 0 by omega]
  have hs := (invertSpec w l.reverse vl.2 ha).1
  rw [List.reverse_reverse] at hs
  refine ⟨hp,by omega,safeLoop hp (by unfold factor; split <;> omega)
    (Nat.mul_div_le N p) hs.1 ?_ ?_⟩
  · intro j hj hu
    change bounded N (read (invert N w l (initial N (f w))) j)
    have hN := hu.trans (Nat.mul_div_le N p)
    rw [hs.2 j hj hN]
    exact stageBound hf w vl hj hN
  · intro j hj hu
    have hjp := Nat.mul_pos h0 hj
    have hN := (Nat.mul_le_mul_left p hu).trans (Nat.mul_div_le N p)
    have hb := (stageBound hf w vp hjp hN).1
    rw [run,downSpec p hp _ _ _ _ hjp,Nat.mul_div_cancel_left _ h0,
      ite_eq_left ⟨Nat.dvd_mul_right _ _,hu⟩] at hb
    let s := invert N w l (initial N (f w))
    change 0 ≤ read s (p*j) - factor w p * read s j
    rw [hs.2 _ hjp hN,hs.2 j hj ((Nat.le_mul_of_pos_left j h0).trans hN)]
    exact hb

end Rectangles.FastSieve
