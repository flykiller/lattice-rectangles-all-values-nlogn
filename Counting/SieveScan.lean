import SieveInvert

namespace Rectangles.FastSieve
open Sieve

structure Cursor where
  acc : Moments
  out : Meter Int

def emit (x y : Table) (i : Nat) (s : Cursor) : Cursor :=
  let n := i+1
  let z := baseline n + value s.acc n
  ⟨update s.acc n (x n) (y n),⟨s.out.data.push z,s.out.ticks+1⟩⟩

def stream (N k : Nat) (x y : Table) : Cursor :=
  k.fold (fun i _ => emit x y i) ⟨⟨0,0,0,0,0⟩,⟨Array.mkEmpty N,0⟩⟩

theorem streamSpec (N k : Nat) (x y : Table) :
    (stream N k x y).acc = scan x y k ∧
    (stream N k x y).out.data.size = k ∧
    (stream N k x y).out.ticks = k ∧
    ∀ i < k, read (stream N k x y).out i = assemble x y (i+1) := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl,by omega⟩
  | succ k ih =>
    obtain ⟨a,b,c,d⟩ := ih
    have step : stream N (k+1) x y = emit x y k (stream N k x y) := by
      rw [stream,Nat.fold_succ]; rfl
    rw [step]
    simp only [emit,a,Array.size_push,b,c,scan,true_and]
    intro i hi
    rw [read,Array.getD_eq_getD_getElem?,Array.getElem?_push,b]
    by_cases h : i < k
    · simpa only [Nat.ne_of_lt h,ite_false,read,Array.getD_eq_getD_getElem?] using d i h
    · have he : i = k := by omega
      subst i
      simp [assemble]

theorem scanAgree {x y u v : Table} {n : Nat}
    (hx : ∀ i, 0 < i → i ≤ n → x i = u i) (hy : ∀ i, 0 < i → i ≤ n → y i = v i) :
    scan x y n = scan u v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scan,scan,hx _ (by omega) (by omega : n+1 ≤ n+1),hy _ (by omega) (by omega : n+1 ≤ n+1)]
    rw [ih (fun i h l => hx i h (by omega)) (fun i h l => hy i h (by omega))]

-- Entries 1 through N in each input column are read once.
def recover (N : Nat) (f : Estimates) : Meter Int :=
  let t := plan N N
  let h := column N false t.rev (f false)
  let c := column N true t.rev (f true)
  let s := (stream N N (X (read h)) (Y (read c))).out
  ⟨s.data,t.flags.ticks + 2*(N+1) + h.ticks + c.ticks + s.ticks⟩

def exactInput (N : Nat) (f : Estimates) :=
  ∀ w i, 0 < i → i ≤ N → f w i = raw w i

theorem columnPrimitive {N : Nat} {f : Estimates} (hf : exactInput N f) (w : Bool) :
    stores N (column N w (plan N N).rev (f w)) (primitive N w) := by
  obtain ⟨a,b⟩ := (columnSpec N w (f w)).1
  refine ⟨a,fun j hj hN => (b _ hj hN).trans ?_⟩
  exact sieveCorrect N w _ _ (fun i hi h => (hf w i hi h).trans (convolution N i w hi h)) _ hj hN

theorem charge (N : Nat) (f : Estimates) :
    (recover N f).ticks = 5*N+3+2*(plan N N).rev.length+3*visits N (plan N N).rev := by
  unfold recover
  simp only [(planSpec N N (Nat.le_refl _)).2.2.1,(columnSpec N false (f false)).2,
    (columnSpec N true (f true)).2,(streamSpec N N _ _).2.2.1]
  omega

theorem recoverSpec {N : Nat} {f : Estimates} (hf : exactInput N f) :
    (recover N f).data.size = N ∧ ∀ i < N, read (recover N f) i = formula N (i+1) := by
  let x := X (read (column N false (plan N N).rev (f false)))
  let y := Y (read (column N true (plan N N).rev (f true)))
  have a : ∀ j, 0 < j → j ≤ N → x j = X (primitive N false) j := by
    intro j hj hN
    unfold x X
    rw [(columnPrimitive hf false).2 _ hj hN]
  have b : ∀ j, 0 < j → j ≤ N → y j = Y (primitive N true) j := by
    intro j hj hN
    unfold y Y
    rw [(columnPrimitive hf true).2 _ hj hN]
  refine ⟨(streamSpec N N x y).2.1,fun i hi => ?_⟩
  change read (stream N N x y).out i = _
  rw [(streamSpec N N x y).2.2.2 i hi,assemble,formula,Nat.add_sub_cancel,
    scanAgree (fun j hj hl => a j hj (by omega)) (fun j hj hl => b j hj (by omega)),momentsCorrect]

end Rectangles.FastSieve
