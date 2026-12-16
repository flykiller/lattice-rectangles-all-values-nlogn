import FastRamProduct

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

abbrev Mem (w : ℕ) := ℕ → Word w
variable {w m a k : ℕ}

/-- The address operand is a register. Both bounds are proved at the actual access. -/
inductive Code where
  | cpu (u : Block)
  | read (d i : Reg)
  | write (i r : Reg)
  | seq (u v : Code)
  | guard (r : Reg) (u : Code)
  | loop (r : Reg) (u : Code)

infixr:54 " ⋆ₘ " => Code.seq

def Code.len : Code → ℕ
  | .cpu u => u.len
  | .read .. | .write .. => 1
  | .seq u v => u.len + v.len
  | .guard _ u => u.len+1
  | .loop _ u => u.len+3

def Code.emit : Code → ℕ → Program
  | .cpu u,a => u.emit a
  | .read d i,_ => [.read d i]
  | .write i r,_ => [.write i r]
  | .seq u v,a => u.emit a ++ v.emit (a+u.len)
  | .guard r u,a => .branch r (a+(u.len+1)) :: u.emit (a+1)
  | .loop r u,a => .branch r (a+(u.len+3)) ::
      (u.emit (a+1) ++ [.alu .sub 3 3 3,.branch 3 a])

theorem Code.length (u : Code) (a : ℕ) : (u.emit a).length = u.len := by
  induction u generalizing a <;> simp [emit,len,emitLen, *]

theorem Code.legal (u : Code) (a : ℕ) {r : Reg} {l : ℕ} (h : Instr.branch r l ∈ u.emit a) :
    l ≤ a+u.len := by
  induction u generalizing a with
  | cpu u => exact Ram.legal u a h
  | read | write => simp [emit] at h
  | seq u v iu iv =>
    rw [emit,List.mem_append] at h
    rw [len]
    rcases h with h|h
    · have := iu _ h; omega
    · have := iv _ h; omega
  | guard x u ih =>
    rw [emit,List.mem_cons] at h
    rw [len]
    rcases h with h|h
    · cases h; omega
    · have := ih _ h; omega
  | loop x u ih =>
    rw [emit,List.mem_cons,List.mem_append] at h
    rw [len]
    rcases h with h|h|h
    · cases h; omega
    · have := ih _ h; omega
    · simp at h; omega

-- Register 3 is scratch on the back edge. k counts every command up to continuation.
inductive Run (m : ℕ) : Code → Bank w → Mem w → Bank w → Mem w → ℕ → Prop where
  | cpu {s t : Bank w} {M : Mem w} {u k} :
      Does (M 0) u s t k → Run m (.cpu u) s M t M k
  | read (s : Bank w) (M : Mem w) (d i : Reg) : (s i).val < m →
      Run m (.read d i) s M (set s d (M (s i).val)) M 1
  | write (s : Bank w) (M : Mem w) (i r : Reg) : (s i).val < m →
      Run m (.write i r) s M s (Function.update M (s i).val (s r)) 1
  | seq {s t v : Bank w} {M T U : Mem w} {u q i j} :
      Run m u s M t T i → Run m q t T v U j → Run m (u ⋆ₘ q) s M v U (i+j)
  | skip {s : Bank w} {M : Mem w} {r : Reg} {u} :
      (s r).val = 0 → Run m (.guard r u) s M s M 1
  | take {s t : Bank w} {M T : Mem w} {r : Reg} {u k} : (s r).val ≠ 0 →
      Run m u s M t T k → Run m (.guard r u) s M t T (1+k)
  | stop {s : Bank w} {M : Mem w} {r : Reg} {u} :
      (s r).val = 0 → Run m (.loop r u) s M s M 1
  | more {s t v : Bank w} {M T U : Mem w} {r : Reg} {u i j} :
      (s r).val ≠ 0 → Run m u s M t T i → Run m (.loop r u) (gate t .sub 3 3 3) T v U j →
      Run m (.loop r u) s M v U (i+3+j)

variable {s t : Bank w} {M T : Mem w} {u : Code} {p : Program}

theorem Run.compile (h : Run m u s M t T k) (hm : 0 < m) (ht : At p a (u.emit a)) :
    Path p m (⟨a,s,M⟩ : State w) ⟨a+u.len,t,T⟩ k := by
  induction h generalizing a with
  | cpu h => exact Does.compile h hm ht
  | read s M d i hi =>
    rw [Code.emit] at ht
    refine .single (c:=charge (s i) (M (s i).val) (M (s i).val)) ?_
    simp only [Rectangles.Paper.step,ht.head,ite_eq_left hi]
    rfl
  | write s M i r hi =>
    rw [Code.emit] at ht
    refine .single (c:=charge (s i) (s r) (s r)) ?_
    simp only [Rectangles.Paper.step,ht.head,ite_eq_left hi]
    rfl
  | seq _ _ ih ig =>
    rw [Code.emit] at ht
    rw [Code.len,← add_assoc]
    have hr := ht.right
    rw [Code.length] at hr
    exact .join (ih ht.left) (ig hr)
  | @skip s M r u he =>
    rw [Code.emit] at ht
    simpa only [he,ite_true,Code.len] using branch (m:=m) (mem:=M) _ ht.head s
  | @take s t M T r u k he _ ih =>
    rw [Code.emit] at ht
    have hh := branch (m:=m) (mem:=M) _ ht.head s
    rw [ite_eq_right he] at hh
    rw [Code.len,add_comm _ 1,← add_assoc]
    exact .join hh (ih ht.tail)
  | @stop s M r u he =>
    rw [Code.emit] at ht
    simpa only [he,ite_true,Code.len] using branch (m:=m) (mem:=M) _ ht.head s
  | @more s t v M T U r u i j he _ _ ih ig =>
    have hh := ig ht
    rw [Code.emit] at ht
    have hv := branch (m:=m) (mem:=M) _ ht.head s
    rw [ite_eq_right he] at hv
    have ho := ht.tail.right
    rw [Code.length] at ho
    have hc := gatePath (m:=m) (mem:=T) ho.head t
    have hb := branch (m:=m) (mem:=T) _ ho.tail.head (gate t .sub 3 3 3)
    rw [ite_eq_left (clear _ _)] at hb
    rw [show i+3+j=1+i+1+1+j by omega]
    exact .join (.join (.join (.join hv (ih ht.tail.left)) hc) hb) hh

def Code.program (u : Code) := u.emit 0 ++ [.halt]

theorem Code.fits {N : ℕ} (hn : N ≤ m) (hs : N < 2^w) (hm : m ≤ 2^w)
    (hu : u.len < 2^w) : Fits u.program N w m := by
  have he : u.program.length = u.len+1 := by simp [program,length]
  refine ⟨hn,hs,hm,by omega,?_⟩
  intro r l h
  rw [program,List.mem_append] at h
  rcases h with h|h
  · have := u.legal 0 h
    omega
  · simp at h

theorem Run.finish (h : Run m u s M t T k) (hm : 0 < m) (hw : 0 < w) :
    ∃ b, Runs u.program m (⟨0,s,M⟩ : State w) ⟨u.len,t,T⟩ (k+1) b ∧ b ≤ 6*w*(k+1) := by
  have ha : At u.program 0 (u.emit 0 ++ [.halt]) := by
    intro i x hx
    rw [zero_add]
    exact hx
  have hh := h.compile hm ha.left
  rw [zero_add] at hh
  have he := ha.right.head
  rw [zero_add,Code.length] at he
  obtain ⟨b,hb⟩ := hh.finish he
  exact ⟨b,hb,runBound hw hb⟩

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
