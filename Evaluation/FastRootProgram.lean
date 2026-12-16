import FastRootMultiply
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

def loadShift : Program := [.one 6,.read 6 6]
def pairProgram := complexBlock.emit 0 ++ (loadShift ++ (roundBlock.emit (complexBlock.len+2) ++ [.halt]))

theorem pairFits (hn : N < 2^w) (hw : 8 ≤ w) : Fits pairProgram N w N := by
  refine ⟨le_rfl,hn,hn.le,?_,?_⟩
  · have hh : pairProgram.length ≤ 2^8 := by decide
    exact hh.trans (Nat.pow_le_pow_right (by decide) hw)
  · intro r j h
    rw [pairProgram,List.mem_append,List.mem_append,List.mem_append] at h
    rw [pairProgram,List.length_append,emitLen,List.length_append,List.length_append,
      emitLen,show loadShift.length = 2 by rfl,List.length_singleton]
    rcases h with h | h | h | h
    · have := legal _ _ h; omega
    · simp [loadShift] at h
    · have := legal _ _ h; omega
    · simp at h

theorem shiftRead {p : Program} (mem : ℕ → Word w) (s : Bank w)
    (hw : 8 ≤ w) (hm : 2 ≤ m) (h : At p a loadShift) :
    ∃ t, Path p m (⟨a,s,mem⟩ : State w) ⟨a+2,t,mem⟩ 2 ∧
      t 4 = s 4 ∧ t 5 = s 5 ∧ t 6 = mem 1 := by
  let r := set s 6 (wrap w 1)
  let t := set r 6 (mem 1)
  have he : 1 < 2^w := one_lt_pow₀ (by decide) (by omega)
  have h1 : (r 6).val = 1 := Nat.mod_eq_of_lt he
  unfold loadShift at h
  have hp : Path p m (⟨a,s,mem⟩ : State w) ⟨a+1,r,mem⟩ 1 := by
    refine .single (c:=charge (wrap w 0) (wrap w 0) (wrap w 1)) ?_
    simp only [Rectangles.Paper.step,h.head]; rfl
  have hq : Path p m (⟨a+1,r,mem⟩ : State w) ⟨a+2,t,mem⟩ 1 := by
    refine .single (c:=charge (r 6) (mem 1) (mem 1)) ?_
    simp only [Rectangles.Paper.step,h.tail.head,h1,ite_eq_left (by omega : 1 < m)]; rfl
  exact ⟨t,hp.join hq,rfl,rfl,rfl⟩

theorem runPair (s : Bank w) (mem : ℕ → Word w) {u v : VecZ}
    (hw : 8 ≤ w) (hn : 2 ≤ N) (hx : mem 0 = (u.1:Word w)) (hy : s 5 = (u.2:Word w))
    (hr : s 6 = (v.1:Word w)) (hi : s 7 = (v.2:Word w)) (hs : mem 1 = (b:Word w))
    (hb : b+1 < w) (hf : R+1 < w) (hh : Width.ShrinkFits R (Fixed.times u v) b) :
    ∃ (t : State w) (j c : ℕ), Runs pairProgram N (⟨0,s,mem⟩ : State w) t j c ∧
      j ≤ 40*w+43 ∧ c ≤ 6*w*(40*w+43) ∧ t.mem = mem ∧
      output t.reg = shrink (2^b) (Fixed.times u v) := by
  obtain ⟨l,⟨x,hl,hrun⟩,hv⟩ := complexMul (by omega) (mem 0) s hx hy hr hi
  have ha : At pairProgram 0 (complexBlock.emit 0 ++ (loadShift ++
      (roundBlock.emit (complexBlock.len+2) ++ [.halt]))) := by
    intro j ins hj; rw [zero_add]; exact hj
  have hd := ha.right
  rw [zero_add,emitLen] at hd
  obtain ⟨r,hp,h4,h5,h6⟩ := shiftRead mem l hw hn hd.left
  have hq : Holds r (Fixed.times u v) := ⟨h4.trans hv.1,h5.trans hv.2⟩
  obtain ⟨t,ht,ht',_⟩ := roundBlockSpec (mem 0) r hq (h6.trans hs) hb hf hh
  have hstart := hrun.compile (by omega : 0 < N) ha.left
  rw [zero_add] at hstart
  have hrest := hd.right
  rw [show loadShift.length=2 by rfl] at hrest
  have hround := ht.compile (by omega : 0 < N) hrest.left
  have hstop := hrest.right.head
  rw [emitLen] at hstop
  obtain ⟨c,hc⟩ := ((hstart.join hp).join hround).finish hstop
  refine ⟨_,_,c,hc,by omega,(runBound (by omega) hc).trans
    (Nat.mul_le_mul_left _ (by omega)),rfl,?_⟩
  change output t = _
  rw [output,ht'.1,ht'.2]
  exact Prod.ext (decoded hh.1.output hf) (decoded hh.2.output hf)
