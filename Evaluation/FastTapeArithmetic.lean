import FastTapeJoin
import FastTapeLeaf
import FastTapeRoot
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape

variable {p q : Form} {e f : ℕ}

def plus (p q : Form) := joinForm p q (add p.code q.code) (·+3) (fun _ => 3) merge
def guardBits (p q : Form) := extra (p.code.bound+q.code.bound+1)
def times (p q : Form) := joinForm p q (mul p.code q.code) (·+guardBits p q)
  (fun H => guardBits p q + (H+guardBits p q)) combine

theorem Verified.plusOK (hp : Verified p e) (hq : Verified q f) :
    Verified (plus p q) (max e f+3) := by
  refine ⟨hp.budget.plus hq.budget,?_,?_⟩
  · intro H
    simp only [plus,joinForm,List.length_cons,List.length_append,hp.size,hq.size]
    omega
  intro R H hR
  have he : H+3+e ≤ R := by omega
  have hf : H+3+f ≤ R := by omega
  have hs := Width.sumStep (hp.budget.run he) (hq.budget.run hf)
  intro W d addr hw' hd ha s' M' hm
  refine joined (H:=H) hp hq he hf ?_ hs (by omega) (by omega) rfl hw' hd ha s' M' hm
  intro w a s M hw hx hy
  exact mergeSpec hw hx hy

theorem Verified.timesOK (hp : Verified p e) (hq : Verified q f) :
    Verified (times p q) (2*max e f+5) := by
  refine ⟨hp.budget.times hq.budget,?_,?_⟩
  · intro H
    simp only [times,joinForm,List.length_cons,List.length_append,hp.size,hq.size]
    omega
  intro R H hR
  have hg := ((hp.budget.cap.plus hq.budget.cap).plus Tensor.capOne).extraBound
  have he : H+guardBits p q+e ≤ R := by unfold guardBits; omega
  have hf : H+guardBits p q+f ≤ R := by unfold guardBits; omega
  have hb : guardBits p q+(H+guardBits p q) ≤ 2*R := by omega
  have hs := (Width.productStep (hp.budget.run he) (hq.budget.run hf) hb).2
  intro W d addr hw' hd ha s' M' hm
  refine joined (H:=H) hp hq he hf ?_ hs (by omega) (by omega) rfl hw' hd ha s' M' hm
  intro w a s M hw hx hy
  exact combineSpec hw hx hy

def diff (p q : Form) := plus p (flip q)
theorem Verified.diffOK (hp : Verified p e) (hq : Verified q f) :
    Verified (diff p q) (max e f+3) := hp.plusOK hq.flipOK

