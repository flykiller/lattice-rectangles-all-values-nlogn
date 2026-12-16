import FastDivisionTables

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m b a i k : ℕ} {s : Bank w} {M : Mem w}

/-- A fixed sequence of slot assignments. A literal is constructed from one.
    This form has no instruction for multiplying native words. -/
inductive Assignment where
  | binary (i j k : ℕ) (o : Arithmetic)
  | literal (k x : ℕ)

namespace Assignment

def limit : Assignment → ℕ
  | .binary i j k _ => max (max i j) k + 1
  | .literal k _ => k + 1

def emit (a : ℕ) : Assignment → Code
  | .binary i j k o => stepAt a i j k o
  | .literal k x => .cpu (addressAt x ▷ .op .band 2 4 4) ⋆ₘ storeAt k

def act (M : Mem w) : Assignment → Mem w
  | .binary i j k o => Function.update M k (o.value (M i) (M j))
  | .literal k x => Function.update M k (x:Word w)

theorem literalSpec (ht : ArithmeticTables m N b M) (hs : Registers N b s)
    (hk : k < N) (x : ℕ) :
    ∃ t, Run m (emit a (.literal k x)) s M t (Function.update M k (x:Word w))
      (emit a (.literal k x)).len ∧ Registers N b t := by
  let r := gate (scratch s x) .band 2 4 4
  have hr : r 2 = (x:Word w) := selfAnd _
  have hh : Does (M 0) (addressAt x ▷ .op .band 2 4 4) s r (x+2+1) :=
    .seq (addressAtSpec s (M 0) x) (.op ..)
  have he := ht.products.table.room
  have hu := storeAtSpec r M (by omega : k < m) ht.room.fits
  rw [hr] at hu
  refine ⟨scratch r k,?_,hs.shift,hs.mask,hs.base⟩
  rw [emit,Code.len,Code.len,Block.len,addressAtLen,Block.len,storeAtLen]
  exact .seq (.cpu hh) hu

theorem spec (u : Assignment) (ht : ArithmeticTables m N b M) (hs : Registers N b s)
    (hb : b < w) (ha : w ≤ b*count a) (hu : u.limit ≤ N) :
    ∃ t, Run m (u.emit a) s M t (u.act M) (u.emit a).len ∧
      Registers N b t ∧ ArithmeticTables m N b (u.act M) := by
  cases u with
  | binary i j k o =>
    have he := ht.products.table.room
    rw [limit] at hu
    obtain ⟨t,hc,hr,_⟩ := stepAtSpec o hs ht.products hb ha
      (by omega : i < m) (by omega : j < m) (by omega : k < N)
    exact ⟨t,hc,hr,ht.below (by omega : k < N) _⟩
  | literal k x =>
    obtain ⟨t,hc,hr⟩ := literalSpec (a:=a) ht hs (show k < N from hu) x
    exact ⟨t,hc,hr,ht.below (show k < N from hu) _⟩

theorem outside (u : Assignment) (hi : u.limit ≤ i) : u.act M i = M i := by
  cases u <;> simp only [limit] at hi <;> exact Function.update_of_ne (by omega) _ _

def program (a : ℕ) : List Assignment → Code
  | [] => .cpu (.one 3)
  | u :: us => u.emit a ⋆ₘ program a us

def slots : List Assignment → ℕ
  | [] => 0
  | u :: us => max u.limit (slots us)

def execute (M : Mem w) : List Assignment → Mem w
  | [] => M
  | u :: us => execute (u.act M) us

theorem programSpec {us : List Assignment} (ht : ArithmeticTables m N b M)
    (hs : Registers N b s) (hb : b < w) (ha : w ≤ b*count a) (hu : slots us ≤ N) :
    ∃ t, Run m (program a us) s M t (execute M us) (program a us).len ∧
      Registers N b t ∧ ArithmeticTables m N b (execute M us) := by
  induction us generalizing s M with
  | nil => exact ⟨set s 3 (wrap w 1),.cpu (.one ..),⟨hs.shift,hs.mask,hs.base⟩,ht⟩
  | cons u us ih =>
    rw [slots,max_le_iff] at hu
    obtain ⟨r,hc,hr,ht'⟩ := spec u ht hs hb ha hu.1
    obtain ⟨t,hj,hg,hu'⟩ := ih ht' hr hu.2
    exact ⟨t,.seq hc hj,hg,hu'⟩

theorem preserved {us : List Assignment} (hi : slots us ≤ i) :
    execute M us i = M i := by
  induction us generalizing M with
  | nil => rfl
  | cons u us ih =>
    rw [slots,max_le_iff] at hi
    rw [execute,ih hi.2,outside u hi.1]

end Assignment


end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
