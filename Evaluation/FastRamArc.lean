import FastRamArcUpdate
namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram
open Rectangles.Paper
open scoped Fin.CommRing
open Line Line.Fixed Line.ZTransform
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {w m b k a i j n N H R : ℕ}


open Seeds (arc)
def arcBody (b : ℕ) := termBlock ▷ withSign ▷ progress b
def arcWork (w H : ℕ) := 10*w+24*K H+72

def Stage (s : Bank w) (H b j : ℕ) (x : Word w) :=
  s 5 = x + ((arc b (D H) j).acc:Word w) ∧
  s 6 = ((K H-j:ℕ):Word w) ∧ s 7 = ((arc b (D H) j).power:Word w)

theorem arcPass (s : Bank w) (hw : 7*K H+4 < w) (hb : 2 ≤ b) (hu : b ≤ 3)
    {x : Word w} (hj : j < K H) (h : Stage s H b j x) :
    ∃ t, Bound (H:Word w) (arcBody b) s t (arcWork w H-3) ∧ Stage t H b (j+1) x := by
  obtain ⟨r,hr,hs,hq⟩ := termSpec s hw hb hu hj.le h.2.1 h.2.2
  obtain ⟨v,hv,ht,he⟩ := signedTerm r hw hj.le (hs.2.1.trans h.2.1)
  obtain ⟨t,hp,ha,h6,h7⟩ := progressSpec (H:Word w) v hb hu
  have hg := hs.trans ht
  have hinv := Seeds.arcInvariant b (D H) j hb (by unfold D; positivity)
  have hn : arc b (D H) (j+1) =
      let a := arc b (D H) j
      ⟨a.power*b*b,-a.sign,a.acc+a.sign*↑(D H/den H b j)⟩ := by
    simp only [arc,Nat.fold_succ,den]
  refine ⟨t,(hr.seq (hv.seq hp)).up (by unfold arcWork; omega),?_⟩
  unfold Stage
  rw [hn]
  dsimp only
  constructor
  · rw [ha,hg.1,h.1,he,hq,hinv.2.1,Int.cast_add,Int.cast_mul,Int.cast_natCast,
      Int.cast_pow,Int.cast_neg,Int.cast_one,add_assoc]
  constructor
  · rw [h6,hg.2.1,h.2.1,show K H-(j+1) = K H-j-1 by omega,Nat.cast_sub (show 1 ≤ K H-j by omega),Nat.cast_one]
  · rw [h7,hg.2.2,h.2.2,Nat.cast_mul,Nat.cast_mul]

theorem arcLoop (s : Bank w) (hw : 7*K H+4 < w) (hb : 2 ≤ b) (hu : b ≤ 3)
    {x : Word w} (hj : j+k = K H) (h : Stage s H b j x) :
    ∃ t, Bound (H:Word w) (.loop 6 (arcBody b)) s t (arcWork w H*k+1) ∧
      t 5 = x + ((arc b (D H) (K H)).acc:Word w) := by
  induction k generalizing s j with
  | zero =>
    have hz : (s 6).val = 0 := by rw [h.2.1,show K H-j=0 by omega,Nat.cast_zero]; rfl
    exact ⟨s,⟨1,by simp,.stop hz⟩,by rw [← hj]; exact h.1⟩
  | succ k ih =>
    have hz : (s 6).val ≠ 0 := by
      rw [h.2.1,valNat ((show K H-j < w by omega).trans Nat.lt_two_pow_self)]
      omega
    obtain ⟨t,⟨i,hi,ht⟩,hs⟩ := arcPass s hw hb hu (by omega) h
    let r := gate t .sub 3 3 3
    have hr : Stage r H b (j+1) x := ⟨hs.1,hs.2.1,hs.2.2⟩
    obtain ⟨u,⟨l,hl,hv⟩,he⟩ := ih r (by omega) hr
    rw [Nat.mul_succ]
    have := show 3 ≤ arcWork w H by unfold arcWork; omega
    exact ⟨u,⟨i+3+l,by omega,.more hz ht hv⟩,he⟩


