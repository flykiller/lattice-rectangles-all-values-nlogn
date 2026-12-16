import FastTapeGenPower
import FastTapeGenList
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

variable {X : Type} {E : Env X} {f g : X → ℕ} {d e : ℕ}

variable {p q : X → Form}
structure Shape (E : Env X) (p : X → Form) : Prop where
  bound : Calc E (fun x => (p x).code.bound)
  params : ∀ {H : X → ℕ}, Calc E H → Batch E (fun x => (p x).args (H x))
  level : ∀ x y, (p x).level = (p y).level
  span : ∀ x y, (p x).span = (p y).span
  body : ∀ x y, (p x).body = (p y).body

theorem Calc.num (hf : Calc E f) : Shape E (fun x => lit (f x)) := by
  constructor <;> simp only [lit,Digits.num] <;> try exact fun _ _ => trivial
  · exact hf
  · intro H hh; exact hf.cons (hh.cons (nilB E))

theorem imagOK (E : Env X) : Shape E (fun _ => unit) := by
  constructor <;> simp only [unit,imag] <;> try exact fun _ _ => trivial
  · exact const E 1
  · intro H hh; exact hh.cons (nilB E)

theorem Calc.root (hf : Calc E f) (hg : Calc E g) : Shape E (fun x => rot (f x) (g x)) := by
  constructor <;> simp only [rot,Digits.phase] <;> try exact fun _ _ => trivial
  · exact const E 1
  · intro H hh; exact hh.cons (hf.cons (hg.cons (nilB E)))

theorem Shape.flip (hp : Shape E p) : Shape E (fun x => Tape.flip (p x)) := by
  refine ⟨hp.bound,fun h => hp.params h,hp.level,hp.span,?_⟩
  intro x y
  simp only [Tape.flip,hp.body x y]

theorem Shape.plus (hp : Shape E p) (hq : Shape E q) :
    Shape E (fun x => Tape.plus (p x) (q x)) := by
  refine ⟨hp.bound.add hq.bound,?_,?_,?_,?_⟩
  · intro H hh
    have hc := const E 3
    exact hc.cons ((hp.params (hh.add hc)).append (hq.params (hh.add hc)))
  · intro x y
    simp only [Tape.plus,joinForm,hp.level x y,hq.level x y]
  · intro x y
    simp only [Tape.plus,joinForm,hp.span x y,hq.span x y]
  · intro x y
    simp only [Tape.plus,joinForm,hp.body x y,hq.body x y,hp.span x y]

theorem Shape.times (hp : Shape E p) (hq : Shape E q) :
    Shape E (fun x => Tape.times (p x) (q x)) := by
  refine ⟨hp.bound.mul hq.bound,?_,?_,?_,?_⟩
  · intro H hh
    have hc := ((hp.bound.add hq.bound).add (const E 1)).extra
    exact (hc.add (hh.add hc)).cons ((hp.params (hh.add hc)).append (hq.params (hh.add hc)))
  · intro x y
    simp only [Tape.times,joinForm,hp.level x y,hq.level x y]
  · intro x y
    simp only [Tape.times,joinForm,hp.span x y,hq.span x y]
  · intro x y
    simp only [Tape.times,joinForm,hp.body x y,hq.body x y,hp.span x y]

theorem Shape.diff (hp : Shape E p) (hq : Shape E q) :
    Shape E (fun x => Tape.diff (p x) (q x)) := hp.plus hq.flip

theorem Shape.args (hp : Shape E p) (n : ℕ) : Batch E (fun x => Tape.args (p x) n) :=
  hp.params ((((hp.bound.add (const E 1)).log.mul (const E (4*n))).add (const E 2)))

