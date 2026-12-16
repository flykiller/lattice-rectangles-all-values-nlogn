import Bridge

namespace Rectangles.FiniteTable

/- Stream the triangular index sets one row at a time.  Only the prefix of
   positions at which a value could be used is traversed. -/
abbrev Bins := Array (Int × Int)

def visit (n : Nat) (f : Bins → Pair → Bins) (s : Bins) : Bins :=
  (List.range (n+1)).foldl (fun u x =>
    (List.range x).foldl (fun v y => if 0 < y then f v (x,y) else v) u) s

theorem visitEq (n : Nat) (f : Bins → Pair → Bins) (s : Bins) :
    visit n f s = (pairs n).foldl f s := by
  simp only [visit, pairs, List.foldl_flatMap, List.foldl_map, List.foldl_filter,
    decide_eq_true_eq]

def read (s : Bins) (i : Nat) (w : Bool) : Int :=
  let v := s[i]?.getD (0,0)
  if w then v.2 else v.1

def add (p : Pair) (s : Bins) (q : Pair) : Bins :=
  s.modify (m p q) (fun v => (v.1+1,v.2+gap p q))

def collect (N : Nat) (s : Bins) (p : Pair) : Bins :=
  if gcdP p = 1 then visit (N / p.1) (add p) s else s

def build (N : Nat) : Bins :=
  visit (N / 2) (collect N) (Array.replicate (N+1) (0,0))

variable {i n N : Nat} {s : Bins}

theorem addRead (hi : i < s.size) (w : Bool) (p q : Pair) :
    (add p s q).size = s.size ∧
    read (add p s q) i w = read s i w + kernel w i p q := by
  refine ⟨Array.size_modify, ?_⟩
  by_cases h : m p q = i <;> cases w <;>
    simp [read, add, Array.getElem?_modify, Array.getElem?_eq_getElem hi, kernel, h]

theorem visitRead (hi : i < s.size) (w : Bool) (f : Bins → Pair → Bins)
    (g : Pair → Int)
    (step : ∀ (u : Bins), i < u.size → ∀ p ∈ pairs n, (f u p).size = u.size ∧
      read (f u p) i w = read u i w + g p) :
    (visit n f s).size = s.size ∧
    read (visit n f s) i w = read s i w + total (pairs n) g := by
  rw [visitEq]
  generalize pairs n = l at step ⊢
  induction l generalizing s with
  | nil => simp [total]
  | cons p l ih =>
    obtain ⟨hs,hv⟩ := step s hi p (by simp)
    obtain ⟨ha,hb⟩ := ih (s:=f s p) (by omega)
      (fun u hu q hq => step u hu q (List.mem_cons_of_mem _ hq))
    simpa only [List.foldl_cons, total, hs, hv, Int.add_assoc] using And.intro ha hb

theorem collectRead (hi : i < s.size) (hN : i ≤ N) (w : Bool) (p : Pair)
    (hp : 0 < p.1) :
    (collect N s p).size = s.size ∧
    read (collect N s p) i w =
      read s i w + total (pairs N) (fun q => prim w p q i) := by
  by_cases hg : gcdP p = 1
  · have hh := visitRead (n:=N/p.1) hi w (add p) (kernel w i p)
      (fun _ hu q _ => addRead hu w p q)
    have hcut := pad N (N/p.1) (Nat.div_le_self _ _) (kernel w i p) (by
      intro q _ hq
      have hh := (Nat.div_lt_iff_lt_mul hp).mp hq
      rw [Nat.mul_comm] at hh
      have hn : m p q ≠ i := by unfold m; omega
      simp [kernel, hn])
    simpa only [collect, hg, ↓reduceIte, prim, hcut] using hh
  · have hz := sumZero (pairs N) (fun q => prim w p q i) (by
      intro q _
      simp [prim, hg])
    simp [collect, hg, hz]

theorem buildRead (hN : i ≤ N) (w : Bool) :
    (build N).size = N+1 ∧ read (build N) i w = primitive N w i := by
  let s : Bins := Array.replicate (N+1) (0,0)
  have hi : i < s.size := by simp [s]; omega
  have hh := visitRead (n:=N/2) hi w (collect N)
    (fun p => total (pairs N) fun q => prim w p q i) (by
      intro u hu p hp
      rw [memPairs] at hp
      exact collectRead hu hN w p (by omega))
  have hcut := pad N (N/2) (Nat.div_le_self _ _)
    (fun p => total (pairs N) fun q => prim w p q i) (by
      intro p _ hp
      apply sumZero
      intro q hq
      rw [memPairs] at hq
      have ht : p.1*2 ≤ p.1*q.1 := Nat.mul_le_mul_left _ (by omega)
      have hn : m p q ≠ i := by unfold m; omega
      simp [prim, kernel, hn])
  have hz : read s i w = 0 := by
    cases w <;> simp [s, read, Nat.lt_succ_of_le hN]
  rw [hz, Int.zero_add] at hh
  rw [primitive, exchange _ _ (fun q p => prim w p q i), hcut]
  rw [show s.size = N+1 by simp [s]] at hh
  exact hh

/-- Emit position j before adding the coefficients at j+1.  Thus row j
    represents F(j+1), with the previous j coefficients already visible. -/
def next (s : Bins) (t : Moments × Array Int) (j : Nat) : Moments × Array Int :=
  let n := j+1
  let z := baseline n + value t.1 n
  let r := update t.1 n (X (fun i => read s i false) n) (Y (fun i => read s i true) n)
  (r, t.2.push z)

def emit (s : Bins) (n : Nat) : Moments × Array Int :=
  (List.range n).foldl (next s) (⟨0,0,0,0,0⟩,#[])

def compute (N : Nat) : Array Int := (emit (build N) N).2

theorem prefixEq (hn : n ≤ N) :
    (emit (build N) n).1 = scan (X (primitive N false)) (Y (primitive N true)) n ∧
    (emit (build N) n).2.size = n ∧
    ∀ j < n, (emit (build N) n).2[j]? = some (formula N (j+1)) := by
  induction n with
  | zero => simp [emit,scan]
  | succ k ih =>
    obtain ⟨hm,hs,hv⟩ := ih (by omega)
    rw [show emit (build N) (k+1) = next (build N) (emit (build N) k) k by
      simp only [emit, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]]
    simp only [next,hm]
    refine ⟨?_,by rw [Array.size_push,hs],?_⟩
    · simp only [scan, X, Y, (buildRead hn false).2, (buildRead hn true).2]
    · intro j hj
      rw [Array.getElem?_push,hs]
      split
      · subst j
        congr 1
        exact assembleCorrect _ _ (k+1)
      · exact hv j (by omega)

theorem computeEq (N : Nat) : compute N = Array.ofFn (fun j : Fin N => formula N (j.val+1)) := by
  obtain ⟨_,hs,hv⟩ := prefixEq (Nat.le_refl N)
  apply Array.ext
  · rw [compute, hs, Array.size_ofFn]
  intro j hj hk
  rw [Array.size_ofFn] at hk
  have he := hv j hk
  change (compute N)[j]? = _ at he
  rw [Array.getElem?_eq_getElem hj] at he
  rw [Array.getElem_ofFn]
  exact Option.some.inj he

end Rectangles.FiniteTable
