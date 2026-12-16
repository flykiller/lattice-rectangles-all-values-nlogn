import FastSingleConvert
import FastFieldCore
import FastSingleTerm
namespace Rectangles.Analysis.Digits.Fast.Single
open Line Line.Fixed Safe Far Level
open Interp (Answer)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k : ℕ} {w p : Bool}



def top : Interp.Output → ℕ
  | none => 0
  | some (_,x,y,z,t) =>
    max (max (lastIndex x) (lastIndex y)) (max (lastIndex z) (lastIndex t))


noncomputable def decode (N s j e : ℕ) (w p : Bool) : Output → ℂ
  | none => 0
  | some (r,x,y,z,t) =>
    let f := value N s w p
    (core N s j w p r.high + f x) +
    (core N s j w p r.mid + f y) +
    (core N s j w p r.low + f z) +
    (leafCore N s e p r.tail + f t)

theorem sideError (hn : 2 ≤ N) (s j e c : ℕ) (w p : Bool) (v : Interp.Output) (hi : top v ≤ k) :
    let T := build N k (needed N (bits k c))
    ‖decode N s j e w p (convert N s k c w p T v) - Interp.decode N s j e w p v‖ ≤ stepSize c := by
  cases v with
  | none => simpa only [convert,decode,Interp.decode,sub_self,norm_zero] using small c
  | some a =>
    rcases a with ⟨r,x,y,z,t⟩
    simp only [top,max_le_iff] at hi
    have h := finishError (k:=k) hn s c w p
    have hu := shifted (core N s j w p r.high) (h _ hi.1.1)
    have hv := shifted (core N s j w p r.mid) (h _ hi.1.2)
    have hl := shifted (core N s j w p r.low) (h _ hi.2.1)
    have ht := shifted (leafCore N s e p r.tail) (h _ hi.2.2)
    exact (sumPair (sumPair (sumPair hu hv) hl) ht).trans_eq (by ring)


noncomputable def result (N s j l r : ℕ) (w p : Bool) (v : Output × Output) :=
  decode N s j r w p v.1 - decode N s j (l-1) w p v.2

theorem errorWith (hn : 2 ≤ N) (s j l r c : ℕ) (w p : Bool)
    (v : Interp.Output × Interp.Output) (hi : max (top v.1) (top v.2) ≤ k) :
    let T := build N k (needed N (bits k c))
    let out := applyBoth N s k c w p T v
    ‖result N s j l r w p out - Interp.result N s j l r w p v‖ ≤ 2*stepSize c := by
  intro T out
  rw [result,Interp.result,sub_sub_sub_comm]
  have hx := sideError hn s j r c w p v.1 (max_le_iff.mp hi).1
  have hy := sideError hn s j (l-1) c w p v.2 (max_le_iff.mp hi).2
  exact ((norm_sub_le _ _).trans (add_le_add hx hy)).trans_eq (by ring)

end Rectangles.Analysis.Digits.Fast.Single
