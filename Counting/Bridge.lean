import Rectangles
import Sieve
namespace Rectangles
open Sieve

theorem memPairs (n : Nat) (p : Pair) :
    p ∈ pairs n ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ n := by
  rcases p with ⟨a,b⟩
  simp [pairs,List.mem_flatMap,List.mem_map]
  omega

theorem uniquePairs (n : Nat) : (pairs n).Nodup := by
  unfold pairs
  suffices ∀ l : List Nat, l.Nodup →
      (l.flatMap fun a => ((List.range a).filter (fun b => 0 < b)).map
        (fun b => (a,b))).Nodup from this _ List.nodup_range
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,ih hl,?_⟩
    · simp only [ne_eq,Prod.mk.injEq,true_and]
      exact List.Pairwise.filter _ List.nodup_range
    · intro p hp q hq he
      subst q
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
      obtain ⟨c,hc,hmem⟩ := List.mem_flatMap.mp hq
      obtain ⟨d,_,he⟩ := List.mem_map.mp hmem
      exact ha (by rw [← (Prod.mk.inj he).1]; exact hc)

theorem sumEq (l : List Pair) (f g : Pair → Int)
    (h : ∀ p ∈ l, f p = g p) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,total,h a (by simp),ih (fun p hp => h p (by simp [hp]))]

theorem sumZero (l : List Pair) (f : Pair → Int)
    (h : ∀ p ∈ l, f p = 0) : total l f = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [total,h a (by simp),ih (fun p hp => h p (by simp [hp])),Int.add_zero]

theorem single (l : List Pair) (nd : l.Nodup) (a : Pair) (v : Int)
    (hv : v ≠ 0 → a ∈ l) : total l (fun p => if p = a then v else 0) = v := by
  by_cases z : v = 0
  · subst v; apply sumZero; simp
  have ha := hv z
  clear hv
  induction l with
  | nil => simp at ha
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.nodup_cons.mp nd
    rw [total]
    by_cases h : p = a
    · subst p
      rw [ite_eq_left rfl, sumZero,Int.add_zero]
      intro q hq
      exact ite_eq_right (fun e : q = a => hp (e ▸ hq))
    · rw [ite_eq_right h,ih hl (by simp [Ne.symm h] at ha; exact ha),Int.zero_add]

def dil (d : Nat) (p : Pair) : Pair := (d*p.1,d*p.2)
def gcdP (p : Pair) := p.1.gcd p.2
def red (p : Pair) : Pair := (p.1/gcdP p,p.2/gcdP p)

theorem restore (p : Pair) : dil (gcdP p) (red p) = p := by
  simp [dil,red,gcdP,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]

theorem normRed (N : Nat) (p : Pair) (hp : p ∈ pairs N) :
    red p ∈ pairs N ∧ gcdP (red p) = 1 := by
  obtain ⟨b,ab,an⟩ := (memPairs _ _).mp hp
  have ha : 0 < p.1 := by omega
  have e := restore p
  have eb := congrArg Prod.snd e
  have ea := congrArg Prod.fst e
  change gcdP p * (red p).2 = p.2 at eb
  change gcdP p * (red p).1 = p.1 at ea
  refine ⟨(memPairs _ _).mpr ⟨?_,?_,Nat.le_trans (Nat.div_le_self _ _) an⟩,
    Nat.gcd_div_gcd_div_gcd_of_pos_left ha⟩
  · apply Nat.lt_of_mul_lt_mul_left (a := gcdP p)
    rw [Nat.mul_zero,eb]; exact b
  · apply Nat.lt_of_mul_lt_mul_left (a := gcdP p)
    rw [ea,eb]; exact ab

theorem dilM (d : Nat) (p q : Pair) : m (dil d p) q = d*m p q := by
  simp [dil,m,Nat.mul_add,Nat.mul_assoc]

theorem dilGap (d : Nat) (p q : Pair) : gap (dil d p) q = d*gap p q := by
  simp only [dil,gap,← Nat.mul_sub,Nat.mul_assoc]

def prim (w : Bool) (p q : Pair) (k : Nat) :=
  if gcdP p = 1 then kernel w k p q else 0

def mass (w : Bool) (p q : Pair) : Int := if w then (gap p q : Int) else 1

theorem convAtom (t n : Nat) (w : Bool) (p q : Pair) (hm : 0 < m p q) :
    conv t w [] (prim w p q) n =
      if m p q ≤ t ∧ gcdP p = 1 ∧ m p q ∣ n then
        factor w (n / m p q) * mass w p q else 0 := by
  induction t with
  | zero => simp [conv,show ¬m p q ≤ 0 by omega]
  | succ t ih =>
    rw [conv,ih]
    by_cases e : m p q = t+1
    · simp [term,clearOf,prim,kernel,mass,e,show ¬ t+1 ≤ t by omega]
      split <;> split <;> simp_all
    · have h : m p q ≤ t+1 ↔ m p q ≤ t := by omega
      simp [term,prim,kernel,e,h]

theorem convTotal (N n : Nat) (w : Bool) (l : List Pair) (f : Pair → Table) :
    conv N w [] (fun i => total l (fun p => f p i)) n =
    total l (fun p => conv N w [] (f p) n) := by
  induction N with
  | zero => rw [conv]; symm; apply sumZero; intros; rfl
  | succ k ih =>
    rw [conv,ih]
    have eq : term w [] (fun i => total l (fun p => f p i)) n (k+1) =
        total l (fun p => term w [] (f p) n (k+1)) := by
      unfold term
      split
      · rw [scale]
      · symm; apply sumZero; intros; simp_all
    rw [eq,addSum]; rfl

theorem positiveM (N : Nat) (p q : Pair) (hp : p ∈ pairs N) (hq : q ∈ pairs N) :
    0 < m p q := by
  rw [memPairs] at hp hq
  have := Nat.mul_pos hp.1 hq.1
  unfold m; omega

theorem dilIn (N n : Nat) (hn : n ≤ N) (p q : Pair)
    (hp : p ∈ pairs N) (hq : q ∈ pairs N) (h : m p q ∣ n) (hn0 : 0 < n) :
    dil (n / m p q) p ∈ pairs N := by
  have hpos := positiveM N p q hp hq
  have hd := Nat.div_pos (Nat.le_of_dvd hn0 h) hpos
  have eq := dilM (n / m p q) p q
  rw [Nat.div_mul_cancel h] at eq
  rw [memPairs] at hp hq ⊢
  refine ⟨Nat.mul_pos hd hp.1,Nat.mul_lt_mul_of_pos_left hp.2.1 hd,?_⟩
  have := Nat.le_mul_of_pos_right (dil (n / m p q) p).1 (show 0 < q.1 by omega)
  unfold m at eq this ⊢
  omega

theorem redDil (p : Pair) (h : gcdP p = 1) (d : Nat) (hd : 0 < d) :
    red (dil d p) = p := by
  unfold gcdP at h
  simp [red,dil,gcdP,Nat.gcd_mul_left,h,Nat.mul_div_cancel_left _ hd]

theorem matchAtom (N n : Nat) (hn : n ≤ N) (hn0 : 0 < n) (w : Bool)
    (p q a : Pair) (hp : p ∈ pairs N) (hq : q ∈ pairs N) (ha : a ∈ pairs N) :
    (if red a = p then kernel w n a q else 0) =
    (if a = dil (n / m p q) p then conv N w [] (prim w p q) n else 0) := by
  have hpos := positiveM N p q hp hq
  rw [convAtom _ _ _ _ _ hpos]
  by_cases good : m p q ≤ N ∧ gcdP p = 1 ∧ m p q ∣ n
  · rw [ite_eq_left good]
    have hd := Nat.div_pos (Nat.le_of_dvd hn0 good.2.2) hpos
    by_cases eq : a = dil (n / m p q) p
    · subst a
      rw [redDil _ good.2.1 _ hd,ite_eq_left rfl,ite_eq_left rfl]
      cases w <;> simp [kernel,dilM,Nat.div_mul_cancel good.2.2,dilGap,mass,factor]
    rw [ite_eq_right eq]
    by_cases er : red a = p
    · rw [ite_eq_left er]
      have ne : m a q ≠ n := by
        intro he
        have e := restore a
        rw [er] at e
        have h := dilM (gcdP a) p q
        rw [e,he] at h
        rw [Nat.div_eq_of_eq_mul_left hpos h] at eq
        exact eq e.symm
      simp [kernel,ne]
    · rw [ite_eq_right er]
  · rw [ite_eq_right good,ite_self]
    by_cases er : red a = p
    · subst p
      have ne : m a q ≠ n := by
        intro he
        have h := dilM (gcdP a) (red a) q
        rw [restore,he,Nat.mul_comm] at h
        have hd : m (red a) q ∣ n := ⟨_,h⟩
        exact good ⟨Nat.le_trans (Nat.le_of_dvd hn0 hd) hn,(normRed N a ha).2,hd⟩
      simp [kernel,ne]
    · rw [ite_eq_right er]

theorem directionSum (N n : Nat) (hn : n ≤ N) (hn0 : 0 < n) (w : Bool)
    (q : Pair) (hq : q ∈ pairs N) :
    total (pairs N) (fun a => kernel w n a q) =
      conv N w [] (fun i => total (pairs N) (fun p => prim w p q i)) n := by
  rw [convTotal N n w _ (fun p => prim w p q)]
  let F := fun a p => if p = red a then kernel w n a q else (0 : Int)
  have he : total (pairs N) (fun a => kernel w n a q) =
      both (pairs N) F := by
    apply sumEq
    intro a ha
    exact (single _ (uniquePairs N) _ _ (fun _ => (normRed N a ha).1)).symm
  rw [he,both,exchange]
  apply sumEq
  intro p hp
  have hm := positiveM N p q hp hq
  have hmem : conv N w [] (prim w p q) n ≠ 0 → dil (n / m p q) p ∈ pairs N := by
    rw [convAtom _ _ _ _ _ hm]
    split
    · rename_i h
      intro _
      exact dilIn N n hn p q hp hq h.2.2 hn0
    · simp
  rw [← single _ (uniquePairs N) _ _ hmem]
  apply sumEq
  intro a ha
  unfold F
  simp only [eq_comm (a := p) (b := red a)]
  exact matchAtom N n hn hn0 w p q a hp hq ha

theorem appendSum (l r : List Pair) (f : Pair → Int) :
    total (l++r) f = total l f + total r f := by
  induction l with
  | nil => simp [total]
  | cons a l ih => simp only [List.cons_append,total,ih,Int.add_assoc]

theorem pad (N n : Nat) (hn : n ≤ N) (f : Pair → Int)
    (hz : ∀ a ∈ pairs N, n < a.1 → f a = 0) :
    total (pairs N) f = total (pairs n) f := by
  induction N with
  | zero => have : n = 0 := by omega
            rw [this]
  | succ N ih =>
    by_cases h : n = N+1
    · rw [h]
    have hsub : ∀ a ∈ pairs N, n < a.1 → f a = 0 := by
      intro a ha
      apply hz
      rw [memPairs] at ha ⊢
      omega
    have e := ih (by omega) hsub
    unfold pairs at e ⊢
    rw [List.range_succ,List.flatMap_append,appendSum,e]
    conv => rhs; rw [← Int.add_zero (total _ f)]
    apply congrArg (_ + ·)
    apply sumZero
    intro a ha
    simp only [List.mem_flatMap,List.mem_singleton,List.mem_map,List.mem_filter,
      List.mem_range,decide_eq_true_eq] at ha
    obtain ⟨_,rfl,b,⟨hb,hpos⟩,rfl⟩ := ha
    apply hz
    · rw [memPairs]; simp [hb,hpos]
    · simp; omega

def raw (w : Bool) (n : Nat) := both (pairs n) (kernel w n)
def primitive (N : Nat) (w : Bool) (i : Nat) :=
  total (pairs N) (fun q => total (pairs N) (fun p => prim w p q i))

theorem convolution (N n : Nat) (w : Bool) (hn0 : 0 < n) (hn : n ≤ N) :
    raw w n = conv N w [] (primitive N w) n := by
  have zero (p q : Pair) (h1 : 0 < p.1) (h2 : n < q.1) :
      kernel w n p q = 0 := by
    have := Nat.le_mul_of_pos_left q.1 h1
    have ne : m p q ≠ n := by unfold m; omega
    simp [kernel,ne]
  unfold primitive raw both
  rw [exchange,convTotal N n w _ (fun q i => total (pairs N) (fun p => prim w p q i))]
  have e : total (pairs N) (fun q => conv N w [] (fun i =>
        total (pairs N) (fun p => prim w p q i)) n) =
      total (pairs N) (fun q => total (pairs N) (fun p => kernel w n p q)) := by
    apply sumEq
    intro q hq
    exact (directionSum N n hn hn0 w q hq).symm
  rw [e,pad N n hn]
  · apply sumEq
    intro q hq
    symm
    apply pad N n hn
    intro p _ hp
    rw [symmetric]
    rw [memPairs] at hq
    exact zero _ _ (by omega) hp
  · intro q _ hq
    apply sumZero
    intro p hp
    rw [memPairs] at hp
    exact zero _ _ (by omega) hq

theorem primitiveCorrect (N : Nat) (w : Bool) (n : Nat) (hn : 0 < n) (hN : n ≤ N) :
    run N w (raw w) (primes N) n = primitive N w n :=
  sieveCorrect N w _ _ (fun i => convolution N i w) n hn hN

#print axioms primitiveCorrect

/- Scaled estimates of the two parts, before their common rounding step. -/
abbrev Estimates := Bool → Nat → Int

def rounded (D : Int) (s e : Estimates) (w : Bool) (i : Nat) :=
  (2*(s w i+e w i)+D)/(2*D)

def accurate (N K : Nat) (D : Int) (φ : Nat → Int) (s e : Estimates) :=
  ∀ (w : Bool) (i : Nat), 0 < i → i ≤ N →
    let err := s w i + e w i - combined K i D φ w;
    -D < 2*err ∧ 2*err < D

def sieved (N : Nat) (D : Int) (s e : Estimates) (w : Bool) :=
  run N w (rounded D s e w) (primes N)

theorem recoverPrimitive (N K : Nat) (bound : N < (K+1)*(K+1))
    (D : Int) (hd : 0 < D) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D)
    (s e : Estimates) (h : accurate N K D φ s e)
    (w : Bool) (i : Nat) (hi : 0 < i) (hN : i ≤ N) :
    sieved N D s e w i = primitive N w i := by
  apply sieveCorrect N w (primitive N w) (rounded D s e w) _ i hi hN
  intro j hj hjN
  rw [← convolution N j w hj hjN]
  exact roundCombined N K j bound hjN D hd φ full w (s w j) (e w j)
    (h w j hj hjN).1 (h w j hj hjN).2

def X (h : Table) (i : Nat) : Int := 4*h i + 2*(((i-1)/2 : Nat) : Int)
def Y (c : Table) (i : Nat) : Int := 4*c i

def output (N : Nat) (D : Int) (s e : Estimates) (n : Nat) :=
  assemble (X (sieved N D s e false)) (Y (sieved N D s e true)) n

def formula (N n : Nat) :=
  baseline n + direct (X (primitive N false)) (Y (primitive N true)) n (n-1)

theorem outputCorrect (N K : Nat) (bound : N < (K+1)*(K+1))
    (D : Int) (hd : 0 < D) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D)
    (s e : Estimates) (h : accurate N K D φ s e)
    (n : Nat) (hn : n ≤ N) : output N D s e n = formula N n := by
  rw [output,assembleCorrect,formula]
  apply congrArg (baseline n + ·)
  have he := recoverPrimitive N K bound D hd φ full s e h
  generalize ht : n-1 = t
  have htN : t ≤ N := by omega
  clear ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [direct,direct,ih (by omega)]
    simp only [X,Y,he false (t+1) (by omega) htN,he true (t+1) (by omega) htN]

#print axioms outputCorrect

def exactS (φ : Nat → Int) (w : Bool) (i : Nat) :=
  both (pairs i) (mainPart φ (kernel w i))

def exactE (K : Nat) (D : Int) (φ : Nat → Int) (w : Bool) (i : Nat) :=
  total (pairs i) (fun p => total (square i) (tailPart K D φ (expanded w i) p))

theorem exactOutput (N K : Nat) (bound : N < (K+1)*(K+1))
    (D : Int) (hd : 0 < D) (φ : Nat → Int) (full : ∀ i, i ≤ K → φ i = D)
    (n : Nat) (hn : n ≤ N) :
    output N D (exactS φ) (exactE K D φ) n = formula N n := by
  apply outputCorrect N K bound D hd φ full _ _ _ n hn
  intro w i _ _
  simp only [combined,exactS,exactE,Int.sub_self,Int.mul_zero]
  omega

#print axioms exactOutput
end Rectangles
