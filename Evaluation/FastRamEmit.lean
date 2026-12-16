import FastRamBlock
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

variable {p : Program} {s t : Bank w} {u : Block} {mem : ℕ → Word w}

theorem branch (r : Reg) (h : p[a]? = some (.branch r b)) (s : Bank w) :
    Path p m (⟨a,s,mem⟩ : State w) ⟨if (s r).val = 0 then b else a+1,s,mem⟩ 1 := by
  refine .single (c:=charge (s r) (wrap w 0) (wrap w 0)) ?_
  simp only [Rectangles.Paper.step,h]

theorem gatePath (h : p[a]? = some (.alu o d x y)) (s : Bank w) :
    Path p m (⟨a,s,mem⟩ : State w) ⟨a+1,gate s o d x y,mem⟩ 1 := by
  refine .single (c:=charge (s x) (s y) (alu o (s x) (s y))) ?_
  simp only [Rectangles.Paper.step,h]
  rfl

theorem Does.compile (h : Does (mem 0) u s t k) (hm : 0 < m)
    (ht : At p a (u.emit a)) :
    Path p m (⟨a,s,mem⟩ : State w) ⟨a+u.len,t,mem⟩ k := by
  induction h generalizing a with
  | one s d =>
    rw [Block.emit] at ht
    refine .single (c:=charge (wrap w 0) (wrap w 0) (wrap w 1)) ?_
    simp only [Rectangles.Paper.step,ht.head]
    rfl
  | op s o d x y =>
    rw [Block.emit] at ht
    exact gatePath ht.head s
  | input s d =>
    rw [Block.emit] at ht
    refine .join (gatePath ht.head s) (.single (c:=charge ((gate s .sub d d d) d)
      (mem 0) (mem 0)) ?_)
    simp only [Rectangles.Paper.step,ht.tail.head,clear,ite_eq_left hm]
    rfl
  | seq _ _ ih ig =>
    rw [Block.emit] at ht
    rw [Block.len,← add_assoc]
    have hr := ht.right
    rw [emitLen] at hr
    exact .join (ih ht.left) (ig hr)
  | @skip s r u he =>
    rw [Block.emit] at ht
    simpa only [he,ite_true,Block.len] using branch (m:=m) (mem:=mem) _ ht.head s
  | @take s t r u k he _ ih =>
    rw [Block.emit] at ht
    have hh := branch (m:=m) (mem:=mem) _ ht.head s
    rw [ite_eq_right he] at hh
    rw [Block.len,add_comm _ 1,← add_assoc]
    exact .join hh (ih ht.tail)
  | @stop s r u he =>
    rw [Block.emit] at ht
    simpa only [he,ite_true,Block.len] using branch (m:=m) (mem:=mem) _ ht.head s
  | @more s t v r u i j he _ _ ih ig =>
    have hh := ig ht
    rw [Block.emit] at ht
    have hv := branch (m:=m) (mem:=mem) _ ht.head s
    rw [ite_eq_right he] at hv
    have ho := ht.tail.right
    rw [emitLen] at ho
    have hc := gatePath (m:=m) (mem:=mem) ho.head t
    have hb := branch (m:=m) (mem:=mem) _ ho.tail.head (gate t .sub 3 3 3)
    rw [ite_eq_left (clear _ _)] at hb
    rw [show i+3+j=1+i+1+1+j by omega]
    exact .join (.join (.join (.join hv (ih ht.tail.left)) hc) hb) hh

def program (u : Block) : Program := u.emit 0 ++ [.halt]

theorem Does.runs (h : Does (mem 0) u s t k) (hm : 0 < m) :
    ∃ b, Runs (program u) m (⟨0,s,mem⟩ : State w) ⟨u.len,t,mem⟩ (k+1) b := by
  have ha : At (program u) 0 (u.emit 0 ++ [.halt]) := by
    intro i x hx
    rw [zero_add]; exact hx
  have hh := h.compile hm ha.left
  rw [zero_add] at hh
  have he := ha.right.head
  rw [zero_add,emitLen] at he
  exact hh.finish he

