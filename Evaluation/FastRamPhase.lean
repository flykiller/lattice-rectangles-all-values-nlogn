import FastRamInitial
import FastRamEmit
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (steps common)
attribute [local irreducible] K D den common
def core := prepareAngle ▷ phaseChain
def coreCost (w H : ℕ) :=
  10*w+24*(steps H+10)+48 + ((20*w+33)*steps H+1+21)

theorem coreSpec (s : Bank w) (h0 : s 0 = (i:Word w)) (h1 : s 1 = (n:Word w))
    (h5 : s 5 = (common H:Word w)) (hi : i ≤ n) (hn : 0 < n)
    (hs : n ≤ 2^R) (hh : H ≤ R) (hw : 22*R+1800 ≤ w) :
    ∃ t, Bound (H:Word w) core s t (coreCost w H) ∧ Holds t ((Digits.phase n i).eval H) := by
  have ht : steps H = 3*(H+80) := rfl
  have hf := Width.phaseFits hn hs hh i
  obtain ⟨r,hr,hv,h6,h7⟩ := initialSpec s h0 h1 h5 hi hn hs (by omega)
  let v := Seeds.start H (common H) true (2*↑(i%n)) n
  have hv0 : Holds r (Seeds.iterate (2^(2*steps H)) v 0) := hv
  obtain ⟨u,hu,huv,u6⟩ := chainSpec (H:Word w) r v hv0 h6 h7
    ((show steps H < w by omega).trans Nat.lt_two_pow_self) (by omega)
    (by omega : 12*R+1102+1 < w) (fun j hj => (hf.raw (j:=j) (by omega)).2.1)
  rw [zero_add] at huv
  obtain ⟨t,he,he'⟩ := finishSpec u huv u6 (by omega : H ≤ 2*steps H)
    (by omega) (by omega : 12*R+1102+1 < w) (hf.raw le_rfl).2.2
  exact ⟨t,hr.seq (hu.seq he.bound),he'⟩

-- Read the order and index only after the two arctangent loops.
def fetchArgs : Program := [.one 0,.read 1 0,.alu .add 0 0 0,.read 0 0]
def phaseProgram : Program :=
  piBlock.emit 0 ++ (fetchArgs ++ (core.emit (piBlock.len+4) ++ [.halt]))

theorem fetchSpec {p : Program} (mem : ℕ → Word w) (s : Bank w)
    (hw : 2 ≤ w) (hm : 3 ≤ m) (h : At p a fetchArgs) :
    ∃ t, Path p m (⟨a,s,mem⟩ : State w) ⟨a+4,t,mem⟩ 4 ∧
      t 0 = mem 2 ∧ t 1 = mem 1 ∧ t 5 = s 5 := by
  let r := set s 0 (wrap w 1)
  let u := set r 1 (mem 1)
  let v := gate u .add 0 0 0
  let t := set v 0 (mem 2)
  have he : 2 < 2^w := lt_of_lt_of_le (by decide : 2 < 2^2) (Nat.pow_le_pow_right (by decide) hw)
  have h1 : (r 0).val = 1 := Nat.mod_eq_of_lt (by omega : 1 < 2^w)
  have h2 : (v 0).val = 2 := by
    change (alu .add (r 0) (r 0)).val = _
    rw [addEq,Fin.val_add,h1]; exact Nat.mod_eq_of_lt he
  unfold fetchArgs at h
  have hp : Path p m (⟨a,s,mem⟩ : State w) ⟨a+1,r,mem⟩ 1 := by
    refine .single (c:=charge (wrap w 0) (wrap w 0) (wrap w 1)) ?_
    simp only [Rectangles.Paper.step,h.head]; rfl
  have hq : Path p m (⟨a+1,r,mem⟩ : State w) ⟨a+2,u,mem⟩ 1 := by
    refine .single (c:=charge (r 0) (mem 1) (mem 1)) ?_
    simp only [Rectangles.Paper.step,h.tail.head,h1,ite_eq_left (by omega : 1 < m)]; rfl
  have hg : Path p m (⟨a+3,v,mem⟩ : State w) ⟨a+4,t,mem⟩ 1 := by
    refine .single (c:=charge (v 0) (mem 2) (mem 2)) ?_
    simp only [Rectangles.Paper.step,h.tail.tail.tail.head,h2,ite_eq_left (by omega : 2 < m)]; rfl
  exact ⟨t,.join (.join (.join hp hq) (gatePath h.tail.tail.head u)) hg,rfl,rfl,rfl⟩

