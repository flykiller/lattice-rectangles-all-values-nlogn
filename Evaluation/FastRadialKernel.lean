import FastRadialBank
namespace Rectangles.Analysis.Digits.Fast.Radial
open Line Line.Fixed Safe Far Level Single
open CyclicRow.Width (Small VectorFits RoundRaw Products ShrinkFits shrinkFits products powSmall rounding)
open TransferWidth (Fr)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s b i c k m j a H R W n L d e q B : ℕ} {w p : Bool} {v u : VecZ}

def Shift (L H : ℕ) (v : VecZ) (B : ℕ) :=
  ShrinkFits (L+2) v (H-B) ∧ VectorFits (L+2) ((frozen H v).eval B)

theorem shift (hv : VectorFits L v) (hh : H ≤ L) (B : ℕ) : Shift L H v B := by
  have ht := shrinkFits hv (b:=H-B) (by omega) le_rfl
  exact ⟨ht,ht.1.output,ht.2.output⟩

def minusOne (H : ℕ) (v : VecZ) := sub (num 1) (frozen H v)
def Difference (L H : ℕ) (v : VecZ) (B : ℕ) :=
  let z := (frozen H v).eval (B+3)
  Shift L H v (B+3) ∧
  ShrinkFits (L+5) ((num 1).eval (B+3)+(-z.1,-z.2)) 3 ∧
  VectorFits (L+5) ((minusOne H v).eval B)

theorem difference (hv : VectorFits L v) (hh : H ≤ L) (hb : B+3 ≤ H) :
    Difference L H v B := by
  let z := (frozen H v).eval (B+3)
  have he := shift hv hh (B+3)
  have hs : VectorFits (L+3) ((num 1).eval (B+3)+(-z.1,-z.2)) := by
    have hu : Small (L+2) ((num 1).eval (B+3)).1 := by
      simpa only [num,Nat.cast_one,one_mul] using (powSmall (B+3)).up (show B+3 ≤ L+2 by omega)
    have ht : Small (L+2) ((num 1).eval (B+3)).2 := TransferWidth.zero _
    exact ⟨hu.sum (by simpa only [CyclicRow.Width.Small,abs_neg] using he.2.1),
      ht.sum (by simpa only [CyclicRow.Width.Small,abs_neg] using he.2.2)⟩
  have hr := shrinkFits hs (b:=3) (by omega) le_rfl
  exact ⟨he,hr,hr.1.output,hr.2.output⟩

def Inverse (L H q : ℕ) (v : VecZ) (B : ℕ) :=
  let t := B+extra (2*q*q)
  let z := (minusOne H v).eval t
  let D := z.1^2+z.2^2
  Difference L H v t ∧ Small (2*L+11) D ∧
  RoundRaw (3*L+13) (z.1*2^(t+B)) D ∧ RoundRaw (3*L+13) (-z.2*2^(t+B)) D ∧
  VectorFits (3*L+13) ((inv q (minusOne H v)).eval B)

theorem inverse {y : ℂ} (hv : VectorFits L v) (hh : H ≤ L)
    (hb : B+extra (2*q*q)+3+2 ≤ H)
    (hg : ∃ f : Code, Good f y) (hy : ‖unpack H v-y‖ ≤ stepSize H) (hx : 1-y ≠ 0) (hc : ‖(1-y)⁻¹‖ ≤ (q:ℝ)) :
    Inverse L H q v B := by
  let t := B+extra (2*q*q)
  let z := (minusOne H v).eval t
  let D := z.1^2+z.2^2
  have ht : t+3+2 ≤ H := hb
  obtain ⟨f,hf⟩ := hg
  have hne : unpack t z ≠ 0 := by
    have h1 := (goodNum 1).minus (Digits.Cached.storedGood hf H v hy)
    rw [Nat.cast_one] at h1
    have h2 := (invEstimate hx hc B (h1.accurate _)).1
    change unpack t ((sub (num 1) (Digits.Cached.stored f H v)).eval t) ≠ 0 at h2
    simpa only [z,minusOne,sub,add,neg,Digits.Cached.stored,frozen,ite_eq_left ht] using h2
  have hd : 0 < D := by
    unfold D
    by_contra! h'
    have h1 : z.1 = 0 := by nlinarith [sq_nonneg z.2]
    have h2 : z.2 = 0 := by nlinarith [sq_nonneg z.1]
    exact hne (by apply Complex.ext <;> simp [unpack,h1,h2])
  have hdif := difference hv hh (show t+3 ≤ H by omega)
  have hz : VectorFits (L+5) z := hdif.2.2
  have hD : Small (2*L+11) D := by
    dsimp only [D]; rw [sq,sq]
    exact ((hz.1.prod hz.1).sum (hz.2.prod hz.2)).up (by omega)
  have h1 := rounding (w:=3*L+13) (hz.1.prod (powSmall (t+B)) |>.up (by omega)) (hD.up (show 2*L+11 ≤ 3*L+11 by omega)) hd
  have ht' : Small (L+5) (-z.2) := by simpa only [CyclicRow.Width.Small,abs_neg] using hz.2
  have h2 := rounding (w:=3*L+13) (ht'.prod (powSmall (t+B)) |>.up (by omega)) (hD.up (show 2*L+11 ≤ 3*L+11 by omega)) hd
  exact ⟨hdif,hD,h1 le_rfl,h2 le_rfl,(h1 le_rfl).output,(h2 le_rfl).output⟩

def Multiply (d B : ℕ) (f g : Code) :=
  let t := extra (f.bound+g.bound+1)
  let a := f.eval (B+t)
  let b := g.eval (B+t)
  Products d a b ∧ ShrinkFits (d+2) (times a b) (t+(B+t)) ∧
  VectorFits (d+2) ((mul f g).eval B)

theorem multiply {f g : Code} {t : ℕ} (ht : t = extra (f.bound+g.bound+1))
    (hf : VectorFits e (f.eval (B+t))) (hg : VectorFits k (g.eval (B+t)))
    (hw : e+k+1 ≤ d) (hb : t+(B+t) ≤ d) : Multiply d B f g := by
  subst t
  have hp := products hf hg hw
  have hq := shrinkFits hp.result hb le_rfl
  exact ⟨hp,hq,hq.1.output,hq.2.output⟩
