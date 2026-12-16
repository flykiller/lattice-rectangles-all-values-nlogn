import Std
namespace Rectangles.Sieve

abbrev Table := Nat → Int

def factor (w : Bool) (d : Nat) : Int := if w then (d : Int) else 1

def down (p : Nat) (c : Int) : Nat → Table → Table
  | 0, f => f
  | k+1, f => down p c k (fun i => if i = p*(k+1) then f i - c*f (k+1) else f i)

theorem downSpec (p : Nat) (hp : 1 < p) (c : Int) (k : Nat) (f : Table)
    (m : Nat) (hm : 0 < m) :
    down p c k f m = if p ∣ m ∧ m/p ≤ k then f m - c*f (m/p) else f m := by
  have pos : 0 < p := by omega
  induction k generalizing f with
  | zero =>
    by_cases h : p ∣ m
    · have hq := Nat.div_pos (Nat.le_of_dvd hm h) pos
      simp [down,h,show ¬m/p ≤ 0 by omega]
    · simp [down,h]
  | succ k ih =>
    rw [down,ih]
    by_cases h : p ∣ m
    · obtain ⟨j,rfl⟩ := h
      rw [Nat.mul_div_cancel_left _ pos]
      have hv : p ∣ p*j := Nat.dvd_mul_right _ _
      have hiff : p*j = p*(k+1) ↔ j = k+1 :=
        ⟨Nat.eq_of_mul_eq_mul_left pos, fun e => by rw [e]⟩
      have gt := Nat.mul_lt_mul_of_pos_right hp (Nat.succ_pos k)
      rw [Nat.one_mul] at gt
      change k+1 < p*(k+1) at gt
      by_cases hj : j ≤ k
      · simp [hv,hiff,hj,show j ≤ k+1 by omega,show j ≠ k+1 by omega,
          show j ≠ p*(k+1) by omega]
      · by_cases eq : j = k+1
        · subst j; simp [hv,hj]
        · simp [hv,hiff,hj,eq,show ¬j ≤ k+1 by omega]
    · have ne : m ≠ p*(k+1) := fun he => h ⟨_,he⟩
      simp [h,ne]

def Prime (p : Nat) := 1 < p ∧ ∀ d : Nat, d ∣ p → 1 < d → d = p

theorem existsPrime (n : Nat) (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n,h,Nat.dvd_refl _⟩
    unfold Prime at h
    simp only [hn,true_and,Classical.not_forall] at h
    obtain ⟨d,hd,h1,ne⟩ := h
    have := Nat.le_of_dvd (by omega : 0 < n) hd
    obtain ⟨p,hp,hpd⟩ := ih d (by omega) h1
    exact ⟨p,hp,Nat.dvd_trans hpd hd⟩

def clearOf (ps : List Nat) (d : Nat) : Bool := ps.all (fun q => decide (¬q ∣ d))

theorem clearMul (ps : List Nat) (p d : Nat) (hp : Prime p) (fresh : p ∉ ps)
    (pr : ∀ q ∈ ps, Prime q) : clearOf ps (p*d) = clearOf ps d := by
  apply Bool.eq_iff_iff.mpr
  simp only [clearOf,List.all_eq_true,decide_eq_true_eq]
  have same (q : Nat) (hq : q ∈ ps) : q ∣ p*d ↔ q ∣ d := by
    have hq1 := (pr q hq).1
    have pos := Nat.gcd_pos_of_pos_left p (by omega : 0 < q)
    have one : q.gcd p = 1 := by
      apply Classical.byContradiction
      intro ht
      have e := (pr q hq).2 _ (Nat.gcd_dvd_left q p) (by omega)
      have e' := hp.2 _ (Nat.gcd_dvd_right q p) (by omega)
      exact fresh (by rw [← e',e]; exact hq)
    rw [← Nat.dvd_gcd_mul_iff_dvd_mul, one, Nat.one_mul]
  exact ⟨fun h q hq => mt (same q hq).mpr (h q hq), fun h q hq => mt (same q hq).mp (h q hq)⟩

def term (w : Bool) (ps : List Nat) (f : Table) (m k : Nat) : Int :=
  if k ∣ m ∧ clearOf ps (m/k) then factor w (m/k) * f k else 0

theorem dividesQ (k p m : Nat) (hk : 0 < k) (h : k ∣ m) :
    p ∣ m/k ↔ k ∣ m/p ∧ p ∣ m := by
  by_cases hp : p = 0
  · subst p
    have e := Nat.mul_div_cancel' h
    simp only [Nat.zero_dvd, Nat.div_zero, Nat.dvd_zero, true_and]
    constructor
    · intro he; rw [he,Nat.mul_zero] at e; exact e.symm
    · intro he; simp [he]
  constructor
  · rintro ⟨j,hj⟩
    have e := (Nat.mul_div_cancel' h).symm
    rw [hj,Nat.mul_left_comm] at e
    exact ⟨⟨j,by rw [e,Nat.mul_div_cancel_left _ (by omega : 0 < p)]⟩,⟨_,e⟩⟩
  · rintro ⟨⟨j,hj⟩,hd⟩
    have e := (Nat.mul_div_cancel' hd).symm
    rw [hj,Nat.mul_left_comm] at e
    exact ⟨j,by rw [e,Nat.mul_div_cancel_left _ hk]⟩

theorem termStep (w : Bool) (ps : List Nat) (f : Table) (p m k : Nat)
    (hk : 0 < k) (hp : Prime p) (fresh : p ∉ ps) (pr : ∀ q ∈ ps, Prime q) :
    term w (p::ps) f m k = term w ps f m k -
      (if p ∣ m then factor w p * term w ps f (m/p) k else 0) := by
  have hc (d : Nat) : clearOf (p::ps) d = (decide (¬p ∣ d) && clearOf ps d) := by
    simp [clearOf]
  by_cases h : k ∣ m
  · by_cases hd : p ∣ m/k
    · obtain ⟨hj,hm⟩ := (dividesQ k p m hk h).mp hd
      have he : m/k = p*(m/p/k) := by
        rw [Nat.div_div_eq_div_mul,Nat.mul_comm p k,← Nat.div_div_eq_div_mul]
        exact (Nat.mul_div_cancel' hd).symm
      have hec := clearMul ps p (m/p/k) hp fresh pr
      have hf : factor w (m/k) = factor w p * factor w (m/p/k) := by
        rw [he]; cases w <;> simp [factor]
      have hclear : clearOf ps (m/k) = clearOf ps (m/p/k) := by rw [he,hec]
      simp only [term,hc,h,hd,hm,hj,hclear,hf]
      cases heq : clearOf ps (m/p/k) <;> simp [Int.mul_assoc]
    · have hnot := mt (dividesQ k p m hk h).mpr hd
      by_cases hm : p ∣ m
      · have hj : ¬k ∣ m/p := fun hh => hnot ⟨hh,hm⟩
        simp [term,hc,h,hd,hm,hj]
      · simp [term,hc,h,hd,hm]
  · by_cases hm : p ∣ m
    · have hj : ¬k ∣ m/p := by
        intro hh
        exact h (Nat.dvd_trans hh ⟨p,(Nat.div_mul_cancel hm).symm⟩)
      simp [term,h,hm,hj]
    · simp [term,h,hm]

def conv (N : Nat) (w : Bool) (ps : List Nat) (f : Table) (m : Nat) : Int :=
  match N with
  | 0 => 0
  | j+1 => conv j w ps f m + term w ps f m (j+1)

theorem convStep (N : Nat) (w : Bool) (ps : List Nat) (f : Table) (p m : Nat)
    (hp : Prime p) (fresh : p ∉ ps) (pr : ∀ q ∈ ps, Prime q) :
    conv N w (p::ps) f m = conv N w ps f m -
      (if p ∣ m then factor w p * conv N w ps f (m/p) else 0) := by
  induction N with
  | zero => simp [conv]
  | succ k ih =>
    rw [conv,ih,termStep w ps f p m (k+1) (by omega) hp fresh pr,conv,conv]
    by_cases h : p ∣ m <;> simp only [h,ite_true,ite_false,Int.mul_add] <;> omega

def run (N : Nat) (w : Bool) (f : Table) : List Nat → Table
  | [] => f
  | p::ps => down p (factor w p) (N/p) (run N w f ps)

theorem invariant (N : Nat) (w : Bool) (f g : Table) (ps : List Nat)
    (input : ∀ i, 0 < i → i ≤ N → g i = conv N w [] f i)
    (distinct : ps.Nodup) (pr : ∀ q ∈ ps, Prime q)
    (m : Nat) (hm : 0 < m) (hN : m ≤ N) :
    run N w g ps m = conv N w ps f m := by
  induction ps generalizing m with
  | nil => exact input m hm hN
  | cons p ps ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have hp := pr p (by simp)
    have rest : ∀ q ∈ ps, Prime q := fun q h => pr q (by simp [h])
    rw [run,downSpec p hp.1 _ _ _ _ hm,convStep N w ps f p m hp fresh rest,ih nd rest m hm hN]
    by_cases h : p ∣ m
    · have hpos : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
      have hq := Nat.div_pos (Nat.le_of_dvd hm h) hpos
      have small := Nat.le_trans (Nat.div_le_self m p) hN
      have hb := (Nat.le_div_iff_mul_le hpos).mpr (Nat.le_trans (Nat.div_mul_le_self m p) hN)
      rw [ite_eq_left ⟨h,hb⟩,ite_eq_left h,ih nd rest (m/p) hq small]
    · simp [h]

def isPrime (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun d => decide (1 < d → ¬ d ∣ p))

theorem primeSpec (p : Nat) : isPrime p = true ↔ Prime p := by
  simp only [isPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,Prime]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,?_⟩
    intro d hd h1
    have := Nat.le_of_dvd (by omega : 0 < p) hd
    have hn : ¬d < p := fun lt => h d lt h1 hd
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp,fun d lt hd hv => (Nat.ne_of_lt lt) (h d hv hd)⟩

def primes (N : Nat) := (List.range (N+1)).filter isPrime

theorem clearSpec (N d : Nat) (hd : 0 < d) (hN : d ≤ N) :
    clearOf (primes N) d = true ↔ d = 1 := by
  simp only [clearOf,primes,List.all_eq_true,List.mem_filter,List.mem_range,
    primeSpec,decide_eq_true_eq]
  constructor
  · intro h
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,hp,hpd⟩ := existsPrime d (by omega)
    have := Nat.le_of_dvd hd hpd
    exact h p ⟨by omega,hp⟩ hpd
  · rintro rfl q ⟨_,hq⟩ he
    exact (Nat.ne_of_gt hq.1) (Nat.eq_one_of_dvd_one he)

theorem lastTerm (N m k : Nat) (w : Bool) (f : Table)
    (hm : 0 < m) (hN : m ≤ N) (hk : 0 < k) :
    term w (primes N) f m k = if m = k then f m else 0 := by
  by_cases h : k ∣ m
  · have hq := Nat.div_pos (Nat.le_of_dvd hm h) hk
    have he := clearSpec N (m/k) hq (Nat.le_trans (Nat.div_le_self m k) hN)
    by_cases eq : m = k
    · subst k
      cases w <;> simp [term,h,Nat.div_self hm,factor,clearSpec N 1 (by decide) (by omega)]
    · have ne : m/k ≠ 1 := by
        intro e
        have := Nat.mul_div_cancel' h
        rw [e,Nat.mul_one] at this
        exact eq this.symm
      simp [term,h,he,eq,ne]
  · have ne : m ≠ k := fun he => h (by rw [he]; exact Nat.dvd_refl _)
    simp [term,h,ne]

theorem finish (N m t : Nat) (w : Bool) (f : Table) (hm : 0 < m) (hN : m ≤ N) :
    conv t w (primes N) f m = if m ≤ t then f m else 0 := by
  induction t with
  | zero => simp [conv,show ¬m ≤ 0 by omega]
  | succ k ih =>
    rw [conv,ih,lastTerm N m (k+1) w f hm hN (by omega)]
    by_cases h : m ≤ k
    · simp [h,show m ≠ k+1 by omega,show m ≤ k+1 by omega]
    · by_cases e : m = k+1
      · simp [e,show ¬k+1 ≤ k by omega]
      · simp [h,e,show ¬m ≤ k+1 by omega]

theorem sieveCorrect (N : Nat) (w : Bool) (f g : Table)
    (input : ∀ i, 0 < i → i ≤ N → g i = conv N w [] f i)
    (m : Nat) (hm : 0 < m) (hN : m ≤ N) :
    run N w g (primes N) m = f m := by
  have nd : (primes N).Nodup := List.Pairwise.filter isPrime List.nodup_range
  have pr : ∀ q ∈ primes N, Prime q :=
    fun q h => (primeSpec q).mp (List.mem_filter.mp h).2
  rw [invariant N w f g (primes N) input nd pr m hm hN,finish N m N w f hm hN,ite_eq_left hN]

#print axioms sieveCorrect
end Rectangles.Sieve
