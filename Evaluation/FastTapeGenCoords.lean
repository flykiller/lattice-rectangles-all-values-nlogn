import FastTapeGenRow
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}

namespace Tape
namespace Gen

abbrev Family (n : ℕ) := Row n → Form
def re (n : ℕ) : Family n := fun x => realF n x.N x.a x.i x.k x.t
def im (n : ℕ) : Family n := fun x => imagF n x.N x.a x.j x.t

theorem axisShape {g : Row n → ℕ} (hg : Calc (row n) g) :
    Shape (row n) (fun x => integer (2*axis x.N (g x))) := by
  let c := fun x : Row n => 257*Short.radius x.N
  have hc : Calc (row n) c := (const _ 257).mul (radius n)
  have he : (fun x => integer (2*axis x.N (g x))) =
      fun x => diff (lit (2*(g x-c x))) (lit (2*(c x-g x))) := by
    funext x
    unfold integer axis c
    congr 2 <;> omega
  rw [he]
  exact ((const _ 2).mul (hg.sub hc)).num.diff ((const _ 2).mul (hc.sub hg)).num

theorem denCalc (n : ℕ) : Calc (row n) (fun x => denom x.N) :=
  (const _ 256).mul (radius n)

theorem coordShape (n : ℕ) : Shape (row n) (re n) ∧ Shape (row n) (im n) := by
  have h1 : Calc (row n) (fun x => x.a) := input 1 (by decide)
  have h2 : Calc (row n) (fun x => x.i) := input 2 (by decide)
  have h3 : Calc (row n) (fun x => x.j) := input 3 (by decide)
  have h4 : Calc (row n) (fun x => x.k) := input 4 (by decide)
  have h5 : Calc (row n) (fun x => x.t) := input 5 (by decide)
  have ha := (h1.exp ⟨1,fun x => by rw [one_mul]; exact x.ha⟩).num
  have hn := const (row n) n
  have hp := hn.root h5
  have hm := hn.root (hn.sub h5)
  exact ⟨(h4.mul (denCalc n)).num.plus (ha.times ((axisShape h2).plus (hp.plus hm))),
    ha.times ((axisShape h3).plus ((imagOK _).times (hm.diff hp)))⟩

theorem Shape.norm {p q : Family n} (hp : Shape (row n) p) (hq : Shape (row n) q) :
    Shape (row n) (fun x => normF (p x) (q x)) :=
  (hp.times hp).plus (hq.times hq)

def cut (n : ℕ) : Family n := fun x => threshold n x.N x.a x.i x.j x.k x.t

theorem cutShape (n : ℕ) : Shape (row n) (cut n) := by
  obtain ⟨hr,hi⟩ := coordShape n
  exact ((const _ 16).num.times (hr.norm hi)).diff ((denCalc n).pow 2).num

