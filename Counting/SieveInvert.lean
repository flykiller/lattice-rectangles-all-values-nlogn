import SieveArray
import Bridge

namespace Rectangles.FastSieve
open Sieve

def read (s : Meter Int) (j : Nat) : Int := s.data.getD j 0

def lower (p : Nat) (c : Int) : Nat → Meter Int → Meter Int
  | 0, s => s
  | k+1, s =>
    let j := p*(k+1)
    let v := read s j - c * read s (k+1)
    lower p c k ⟨s.data.setIfInBounds j v,s.ticks+1⟩

def stores (N : Nat) (s : Meter Int) (f : Table) :=
  s.data.size = N+1 ∧ ∀ j, 0 < j → j ≤ N → read s j = f j

theorem lowerSpec {N p k : Nat} {s : Meter Int} {f : Table} (c : Int)
    (hp : 0 < p) (h : p*k ≤ N) (hs : stores N s f) :
    stores N (lower p c k s) (down p c k f) ∧ (lower p c k s).ticks = s.ticks+k := by
  induction k generalizing s f with
  | zero => exact ⟨hs,rfl⟩
  | succ k ih =>
    rw [lower,down]
    have hj : 0 < p*(k+1) := Nat.mul_pos hp (by omega)
    have hk : k+1 ≤ N := Nat.le_trans (Nat.le_mul_of_pos_left _ hp) h
    let j := p*(k+1)
    let b : Meter Int := ⟨s.data.setIfInBounds j (read s j - c*read s (k+1)),s.ticks+1⟩
    have hh : stores N b (fun i => if i = j then f i - c*f (k+1) else f i) := by
      refine ⟨Array.size_setIfInBounds.trans hs.1,fun i hi hN => ?_⟩
      change (s.data.setIfInBounds j _).getD i 0 = _
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
      by_cases he : i = j
      · subst i
        rw [ite_eq_left rfl,ite_eq_left (show j < s.data.size by rw [hs.1]; exact Nat.lt_succ_of_le h)]
        simp only [Option.getD_some,ite_true,hs.2 j hj h,hs.2 _ (by omega : 0 < k+1) hk]
      · dsimp only; rw [ite_eq_right (Ne.symm he),ite_eq_right he,← Array.getD_eq_getD_getElem?]
        exact hs.2 i hi hN
    obtain ⟨a,t⟩ := ih (Nat.le_trans (Nat.mul_le_mul_left p (Nat.le_succ k)) h) hh
    exact ⟨a,t.trans (by dsimp [b]; omega)⟩

def sweep (N : Nat) (w : Bool) (s : Meter Int) (p : Nat) :=
  lower p (factor w p) (N/p) ⟨s.data,s.ticks+1⟩

def invert (N : Nat) (w : Bool) (ps : List Nat) (a : Array Int) : Meter Int :=
  ps.foldl (sweep N w) ⟨a,0⟩

theorem invertSpec {N : Nat} {a : Array Int} {f : Table} (w : Bool) (ps : List Nat)
    (hp : ∀ p ∈ ps, Prime p) (ha : stores N ⟨a,0⟩ f) :
    stores N (invert N w ps.reverse a) (run N w f ps) ∧
    (invert N w ps.reverse a).ticks = ps.length+visits N ps.reverse := by
  induction ps with
  | nil => exact ⟨ha,rfl⟩
  | cons p ps ih =>
    obtain ⟨e,g⟩ := ih (fun q hq => hp q (by simp [hq]))
    let s := invert N w ps.reverse a
    have hpos := (hp p (by simp)).1
    have h : stores N ⟨s.data,s.ticks+1⟩ (run N w f ps) := e
    obtain ⟨u,v⟩ := lowerSpec (factor w p) (by omega : 0 < p) (Nat.mul_div_le N p) h
    rw [List.reverse_cons,run]
    have step : invert N w (ps.reverse ++ [p]) a = sweep N w s p := by
      simp only [invert,List.foldl_append,List.foldl_cons,List.foldl_nil,s]
    rw [step]
    refine ⟨u,v.trans ?_⟩
    change s.ticks = _ at g
    simp only [visits,List.map_append,List.map_singleton,List.length_cons] at g ⊢
    have app (l : List Nat) (x : Nat) : (l ++ [x]).sum = l.sum + x := by
      induction l with
      | nil => simp
      | cons q l ih => simp [ih,Nat.add_assoc]
    rw [app]
    omega

def column (N : Nat) (w : Bool) (ps : List Nat) (f : Table) :=
  invert N w ps (Array.ofFn fun i : Fin (N+1) => if i.val = 0 then 0 else f i.val)

theorem columnSpec (N : Nat) (w : Bool) (f : Table) :
    let ps := (plan N N).rev
    stores N (column N w ps f) (run N w f (primes N)) ∧
    (column N w ps f).ticks = ps.length + visits N ps := by
  dsimp only
  rw [(planSpec N N (Nat.le_refl _)).2.1,List.length_reverse]
  refine invertSpec _ _ (fun p h => (primeSpec p).mp (List.mem_filter.mp h).2)
    ⟨Array.size_ofFn,fun j hj hN => ?_⟩
  simp [read,Array.getD_eq_getD_getElem?,show j < N+1 by omega,show j ≠ 0 by omega]

end Rectangles.FastSieve
