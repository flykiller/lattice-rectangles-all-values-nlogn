import PaperBits
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

abbrev Bank (w : ℕ) := Reg → Word w
def set (s : Bank w) (r : Reg) (x : Word w) : Bank w := Function.update s r x
def gate (s : Bank w) (o : Op) (d x y : Reg) := set s d (alu o (s x) (s y))

-- A code fragment starts at its supplied absolute PC. The following
-- instruction lies outside the fragment, even when it is a branch target.
inductive Block where
  | one (d : Reg)
  | op (o : Op) (d x y : Reg)
  | input (d : Reg)
  | seq (u v : Block)
  | guard (r : Reg) (body : Block)
  | loop (r : Reg) (body : Block)

infixr:55 " ▷ " => Block.seq

def Block.len : Block → ℕ
  | .one _ | .op .. => 1
  | .input _ => 2
  | .seq u v => u.len + v.len
  | .guard _ u => u.len+1
  | .loop _ u => u.len+3

def Block.emit : Block → ℕ → Program
  | .one d,_ => [.one d]
  | .op o d x y,_ => [.alu o d x y]
  | .input d,_ => [.alu .sub d d d,.read d d]
  | .seq u v,a => u.emit a ++ v.emit (a+u.len)
  | .guard r u,a => .branch r (a+(u.len+1)) :: u.emit (a+1)
  | .loop r u,a => .branch r (a+(u.len+3)) ::
      (u.emit (a+1) ++ [.alu .sub 3 3 3,.branch 3 a])

theorem emitLen (u : Block) (a : ℕ) : (u.emit a).length = u.len := by
  induction u generalizing a <;> simp [Block.emit,Block.len, *]

-- A bounded number of steps. Every loop back edge clears scratch register 3.
inductive Does (z : Word w) : Block → Bank w → Bank w → ℕ → Prop
  | one (s d) : Does z (.one d) s (set s d (wrap w 1)) 1
  | op (s o d x y) : Does z (.op o d x y) s (gate s o d x y) 1
  | input (s d) : Does z (.input d) s (set (gate s .sub d d d) d z) 2
  | seq {u v s t r i j} : Does z u s t i → Does z v t r j → Does z (u ▷ v) s r (i+j)
  | skip {s : Bank w} {r : Reg} {u} : (s r).val = 0 → Does z (.guard r u) s s 1
  | take {s t : Bank w} {r : Reg} {u k} : (s r).val ≠ 0 → Does z u s t k →
      Does z (.guard r u) s t (1+k)
  | stop {s : Bank w} {r : Reg} {u} : (s r).val = 0 → Does z (.loop r u) s s 1
  | more {s t v : Bank w} {r : Reg} {u i j} : (s r).val ≠ 0 → Does z u s t i →
      Does z (.loop r u) (gate t .sub 3 3 3) v j → Does z (.loop r u) s v (i+3+j)

-- Actual transitions of the paper RAM up to the continuation.
inductive Path (p : Program) (m : ℕ) : State w → State w → ℕ → Prop
  | single {s t c} : Rectangles.Paper.step p m s = some (t,c) → Path p m s t 1
  | join {s t v i j} : Path p m s t i → Path p m t v j → Path p m s v (i+j)

theorem Path.finish {p : Program} {s t : State w} (h : Path p m s t k)
    (ht : p[t.pc]? = some .halt) : ∃ b, Runs p m s t (k+1) b := by
  suffices ∀ {s t : State w} {k} (_ : Path p m s t k) {v j b},
      Runs p m t v j b → ∃ c, Runs p m s v (k+j) c from this h (.halt ht)
  intro x y l g
  induction g with
  | single h => intro v j b hr; rw [add_comm]; exact ⟨_,.more h hr⟩
  | join _ _ ih ig =>
    intro v j b hr
    obtain ⟨c,hc⟩ := ig hr
    rw [add_assoc]
    exact ih hc

def At (p : Program) (a : ℕ) (u : Program) :=
  ∀ i ins, u[i]? = some ins → p[a+i]? = some ins

variable {p u v : Program} {ins : Instr}

theorem At.head (h : At p a (ins::u)) : p[a]? = some ins := h 0 ins rfl
theorem At.tail (h : At p a (ins::u)) : At p (a+1) u := by
  intro i x hx
  rw [show a+1+i=a+(i+1) by omega]
  exact h (i+1) x hx

theorem At.left (h : At p a (u++v)) : At p a u := by
  intro i x hx
  have hi : i < u.length := by
    by_contra! hle
    rw [List.getElem?_eq_none hle] at hx
    contradiction
  exact h i x (by rw [List.getElem?_append_left hi,hx])

theorem At.right (h : At p a (u++v)) : At p (a+u.length) v := by
  intro i x hx
  rw [add_assoc]
  apply h
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,hx]

theorem subSelf (x : Word w) : (alu .sub x x).val = 0 := by
  simp [alu,wrap]

theorem clear (s : Bank w) (d : Reg) : ((gate s .sub d d d) d).val = 0 := by
  simp only [gate,set,Function.update_self,subSelf]

