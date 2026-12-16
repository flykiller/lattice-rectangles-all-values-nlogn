import FastTapeGenBase
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

variable {xs ys : X → List ℕ}
def Batch (E : Env X) (xs : X → List ℕ) :=
  ∃ fs : List (X → ℕ), (∀ x, fs.map (fun q => q x) = xs x) ∧ ∀ q ∈ fs, Calc E q

theorem nilB (E : Env X) : Batch E (fun _ => []) :=
  ⟨[],fun _ => rfl,by simp⟩
theorem Calc.cons (hf : Calc E f) (h : Batch E xs) : Batch E (fun x => f x :: xs x) := by
  obtain ⟨fs,he,hc⟩ := h
  refine ⟨f::fs,fun x => by rw [List.map_cons,he],?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst q; exact hf
  · exact hc q hq

theorem Batch.append (h : Batch E xs) (g' : Batch E ys) : Batch E (fun x => xs x ++ ys x) := by
  obtain ⟨fs,he,hc⟩ := h
  obtain ⟨gs,hg,hd⟩ := g'
  refine ⟨fs++gs,fun x => by rw [List.map_append,he,hg],?_⟩
  intro q hq
  exact (List.mem_append.mp hq).elim (hc q) (hd q)

def Writes (E : Env X) (a : ℕ) (xs : X → List ℕ) :=
  ∃ (u : Part) (c : ℕ), ∀ (x : X) {w : ℕ}, 1800 ≤ w → c*E.P x ≤ w →
    ∀ (s : Bank w) (M : Mem w), Given E x M →
    ∃ t L, Run u s M t L ∧ Low M L a ∧ Loaded L a (xs x)

theorem Batch.write (h : Batch E xs) (ha : E.slots ≤ a) : Writes E a xs := by
  obtain ⟨fs,he,hc⟩ := h
  rw [← funext he]
  clear he
  induction fs generalizing a with
  | nil =>
    refine ⟨.cpu (.one 0),0,?_⟩
    intro x w hw _ s M _
    have := quotaLo hw
    refine ⟨_,_,.cpu ((Does.one s 0).bound.up (by omega)),fun _ _ => rfl,?_⟩
    intro j v hj; simp at hj
  | cons f fs ih =>
    obtain ⟨p,i,hp⟩ := (hc f (by simp)).build a ha
    obtain ⟨q,j,hq⟩ := ih (a:=a+1) (by omega) (fun u hu => hc u (List.mem_cons_of_mem _ hu))
    refine ⟨p ⋄ .save a 4 ⋄ q,i+j,?_⟩
    intro x w hw hw' s M hm
    rw [add_mul] at hw'
    obtain ⟨t,L,ht,hl,h4⟩ := hp x hw (by omega) s M hm
    let r := point t a
    let D := Function.update L a (r 4)
    have hd : Low M D a := by
      intro k h
      rw [show D k = L k from Function.update_of_ne (by omega) _ _,hl _ h]
    obtain ⟨v,A,hv,hA,hv'⟩ := hq x hw (by omega) r D (hm.transfer hd ha)
    refine ⟨v,A,ht.seq (.seq (.save ..) hv),hd.trans (hA.down (by omega)),?_⟩
    intro k b hk
    cases k with
    | zero =>
      simp only [List.map_cons,List.getElem?_cons_zero,Option.some.injEq] at hk
      subst b
      rw [Nat.add_zero,hA _ (by omega),show D a = r 4 from Function.update_self ..]
      exact h4
    | succ k =>
      rw [show a+k.succ=a+1+k by omega]
      exact hv' k b hk

