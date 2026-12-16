import FastRamResult
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

abbrev Mem (w : ℕ) := ℕ → Word w
-- An address in this fixed expression is a program constant.
def addr : ℕ → Block
  | 0 => .one 3 ▷ .op .sub 2 2 2
  | a+1 => addr a ▷ .op .add 2 2 3

def point (s : Bank w) (a : ℕ) := set (set s 3 1) 2 (a:Word w)
theorem addrSpec (s : Bank w) (z : Word w) (a : ℕ) :
    Does z (addr a) s (point s a) (a+2) := by
  induction a with
  | zero =>
    have e : point s 0 = gate (set s 3 (wrap w 1)) .sub 2 2 2 := by
      simp [point,gate,set,wrapEq,subEq]
    rw [e]; exact .seq (i:=1) (j:=1) (.one ..) (.op ..)
  | succ a ih =>
    have e : point s (a+1) = gate (point s a) .add 2 2 3 := by
      have h : point s a 3 = 1 := rfl
      have g : point s a 2 = (a:Word w) := rfl
      unfold gate
      rw [g,h,addEq,point,point,Nat.cast_succ]
      simp only [set,Function.update_idem]
    rw [e]
    exact .seq (i:=a+2) (j:=1) ih (.op ..)

inductive Part where
  | cpu (u : Block)
  | get (a : ℕ) (r : Reg)
  | save (a : ℕ) (r : Reg)
  | seq (u v : Part)
infixr:54 " ⋄ " => Part.seq

def Part.len : Part → ℕ
  | .cpu u => u.len
  | .get a _ | .save a _ => a+3
  | .seq u v => u.len+v.len

def Part.emit : Part → ℕ → Program
  | .cpu u,l => u.emit l
  | .get a r,l => (addr a).emit l ++ [.read r 2]
  | .save a r,l => (addr a).emit l ++ [.write 2 r]
  | .seq u v,l => u.emit l ++ v.emit (l+u.len)

theorem addrLen (a : ℕ) : (addr a).len = a+2 := by
  induction a <;> simp [addr,Block.len, *] 
theorem partLen (u : Part) (l : ℕ) : (u.emit l).length = u.len := by
  induction u generalizing l <;> simp [Part.emit,Part.len,emitLen,addrLen, *]

def Part.room : Part → ℕ
  | .cpu _ => 1
  | .get a _ | .save a _ => a+1
  | .seq u v => max u.room v.room

def load (s : Bank w) (a : ℕ) (r : Reg) (x : Word w) := set (point s a) r x
def quota (w : ℕ) := 128*w^2

-- Each CPU block has its own proof of the time budget.
inductive Run : Part → Bank w → Mem w → Bank w → Mem w → Prop where
  | cpu {s t : Bank w} {u : Block} {M : Mem w} :
      Bound (M 0) u s t (quota w) → Run (.cpu u) s M t M
  | get (a r) (s : Bank w) (M : Mem w) :
      Run (.get a r) s M (load s a r (M a)) M
  | save (a r) (s : Bank w) (M : Mem w) :
      Run (.save a r) s M (point s a) (Function.update M a (point s a r))
  | seq {s t v : Bank w} {M L D : Mem w} {u q} :
      Run u s M t L → Run q t L v D → Run (u ⋄ q) s M v D

def Part.time : Part → ℕ → ℕ
  | .cpu _,w => quota w
  | .get a _,_ | .save a _,_ => a+3
  | .seq u v,w => u.time w + v.time w

theorem quotaLo (hw : 1800 ≤ w) : 50*w+100 ≤ quota w := by
  unfold quota; nlinarith

variable {p : Program} {s t : Bank w} {M L : Mem w} {u : Part}
theorem Run.compile (h : Run u s M t L) (hm : u.room ≤ m) (hw : m ≤ 2^w)
    (ht : At p a (u.emit a)) :
    ∃ k ≤ u.time w, Path p m (⟨a,s,M⟩ : State w) ⟨a+u.len,t,L⟩ k := by
  induction h generalizing a with
  | cpu hb =>
    obtain ⟨k,hk,hb⟩ := hb
    exact ⟨k,hk,hb.compile hm ht⟩
  | get j r s M =>
    rw [Part.emit] at ht
    rw [Part.room] at hm
    have hg := ht.right.head
    rw [emitLen,addrLen] at hg
    have he : (point s j 2).val = j := valNat (by omega)
    refine ⟨j+2+1,le_rfl,?_⟩
    have ha := (addrSpec s (M 0) j).compile (by omega : 0 < m) ht.left
    rw [addrLen] at ha
    refine ha.join (.single (c:=charge (point s j 2) (M j) (M j)) ?_)
    simp only [Rectangles.Paper.step,hg,he,ite_eq_left (show j < m by omega),Part.len,show a+(j+3)=a+(j+2)+1 by omega]
    rfl
  | save j r s M =>
    rw [Part.emit] at ht
    rw [Part.room] at hm
    have hg := ht.right.head
    rw [emitLen,addrLen] at hg
    have he : (point s j 2).val = j := valNat (by omega)
    refine ⟨j+2+1,le_rfl,?_⟩
    have ha := (addrSpec s (M 0) j).compile (by omega : 0 < m) ht.left
    rw [addrLen] at ha
    refine ha.join (.single (c:=charge (point s j 2) (point s j r) (point s j r)) ?_)
    simp only [Rectangles.Paper.step,hg,he,ite_eq_left (show j < m by omega),Part.len,show a+(j+3)=a+(j+2)+1 by omega]
  | seq _ _ ih ig =>
    rw [Part.emit] at ht
    rw [Part.room,max_le_iff] at hm
    have hr := ht.right
    rw [partLen] at hr
    obtain ⟨x,hx,he⟩ := ih hm.1 ht.left
    obtain ⟨y,hy,hg⟩ := ig hm.2 hr
    rw [Part.len,← add_assoc]
    exact ⟨_,Nat.add_le_add hx hy,he.join hg⟩

