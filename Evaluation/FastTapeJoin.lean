import FastTapeLayout
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {p q : Form} {e f : ℕ}

def joinForm (p q : Form) (c : Code) (B b : ℕ → ℕ) (op : ℕ → Part) : Form :=
  ⟨c,max p.level q.level+2,1+(p.span+q.span),
   fun H => b H :: (p.args (B H) ++ q.args (B H)),
   fun d a =>
     p.body (d-2) (a+1) ⋄ stash (d-2) ⋄ q.body (d-2) (a+1+p.span) ⋄
     op (d-2+1) ⋄ finish a⟩

def Combines (op : ℕ → Part) (x y v : VecZ) :=
  ∀ {w a : ℕ} {s : Bank w} {M : Mem w}, 1800 ≤ w → Saved M a x → Holds s y →
    ∃ t, Run (op a) s M t M ∧ Holds t v

theorem joined {c : Code} {B b : ℕ → ℕ} {op : ℕ → Part} {v : VecZ} {k : ℕ}
    (hp : Verified p e) (hq : Verified q f)
    (he : B H+e ≤ R) (hf : B H+f ≤ R)
    (hop : Combines op (p.code.eval (B H)) (q.code.eval (B H)) v)
    (hr : Width.ShrinkFits k v (b H)) (hk : k ≤ 2*R+9) (hb : b H ≤ 2*R+3)
    (hc : shrink (2^(b H)) v = c.eval H) : Works R H (joinForm p q c B b op) := by
  intro w d a hw hd ha s M hM
  change max p.level q.level+2 ≤ d at hd
  change Loaded M a (b H :: (p.args (B H) ++ q.args (B H))) at hM
  have hh : d-2+2 = d := by omega
  obtain ⟨t,L,ht,hl,hx⟩ := hp.works he (a:=a+1) hw (show p.level ≤ d-2 by omega) (by omega) s M hM.next.left
  obtain ⟨u,D,hu,hu',hs⟩ := stashSpec (d-2) hx L
  rw [hh] at hu'
  have hg := (hl.up (show d-2 ≤ d by omega)).trans hu'
  have hv := hM.next.right.transfer hg (by omega)
  rw [hp.size] at hv
  obtain ⟨r,A,hrun,hr',hy⟩ := hq.works hf (a:=a+1+p.span) hw (show q.level ≤ d-2 by omega) (by omega) u D hv
  have hkeep := hg.trans (hr'.up (by omega))
  have hs' : Saved A (d-2+1) (p.code.eval (B H)) := by
    unfold Saved
    rw [hr' (d-2+1) (by omega),hr' (d-2+1+1) (by omega)]
    exact hs
  obtain ⟨z,hz,hz'⟩ := hop (by omega) hs' hy
  obtain ⟨y,hy',ho⟩ := finishSpec hz' (hM.transfer hkeep ha).first (by omega) (by omega) (by omega) hr
  rw [hc] at ho
  exact ⟨y,A,ht.seq (hu.seq (hrun.seq (hz.seq hy'))),hkeep,ho⟩

