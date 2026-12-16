import FastReadBranch
import FastCellStable

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w m a c N i j k : ℕ} {s : Bank w} {M : Mem w}

namespace Cells.World
open Line
variable {α β : Type} {W : World α} {x : α}
variable {f g : α → ℤ} {n p : α → ℕ}

open Calc

theorem smallNatLe {t y R : ℕ} (h : Width.Small R (y:ℤ)) (ht : t ≤ y) :
    Width.Small R (t:ℤ) := by
  have hh : |(y:ℤ)| ≤ 2^R := h
  rw [abs_of_nonneg (by positivity)] at hh
  change |(t:ℤ)| ≤ 2^R
  rw [abs_of_nonneg (by positivity)]
  exact le_trans (by exact_mod_cast ht) hh

def atLevel (power : Bool) (x : ℕ) :=
  if power then 2^(Nat.log 2 x) else Nat.log 2 x

theorem atLevelLe (b : Bool) {x : ℕ} (h : 0 < x) : atLevel b x ≤ x := by
  have hp := Nat.pow_log_le_self 2 h.ne'
  cases b
  · exact Nat.lt_two_pow_self.le.trans hp
  · exact hp

theorem readLevel (hn : Num W.env n) (hp : ∀ x, 0 < n x) (b : Bool) :
    Num W.env (fun x ↦ atLevel b (n x)) := by
  obtain ⟨⟨D,hd⟩,d⟩ := realize hn.val
  apply Reads.z
  constructor
  · exact ⟨D,fun x h ↦ smallNatLe (hd x h) (atLevelLe b (hp x))⟩
  · intro k hk
    obtain ⟨u,L,C,t⟩ := d k hk
    let j := if b then k+1 else k
    refine ⟨u.seq ((levelBlock k k).seq (moveWord j k)),max (k+2) L,max C (D+3),?_⟩
    intro x hL a c w m s M hC g hr h₁
    have hh : k+1 < W.N x := by omega
    have hj : j < W.N x := by unfold j; split <;> omega
    apply (t x (by omega) (by omega) g hr h₁).seq
    rintro r R hR ⟨he,hs⟩
    have hw := g.room (precRoom (D:=D) g.large (by omega))
    have hv : (R k).val = n x := by
      apply uintOfDecoded g.positiveWidth
      rw [he]
      exact decoded (hd x g.large) (by omega)
    apply (levelRun (i:=k) g hR (by omega) hh (by rw [hv]; exact hp x)).seq
    rintro t T hT ⟨h₁,h₂,h₃⟩
    have ht : (T j).val = atLevel b (n x) := by
      rw [hv] at h₁ h₂
      cases b
      · exact h₁
      · exact h₂
    apply (moveWordSpec (i:=j) (j:=k) g hT hj (by omega)).weaken
    rintro U ⟨h₄,h₅⟩
    constructor
    · change U k = ((atLevel b (n x) : ℤ):Word w)
      rw [h₄,Int.cast_natCast,← ht,castVal]
    · intro l hl e
      rw [h₅ l (by omega),h₃ l (by omega) (by omega),hs l hl e]

theorem readLog (hn : Num W.env n) (hp : ∀ x, 0 < n x) :
    Num W.env (fun x ↦ Nat.log 2 (n x)) := readLevel hn hp false

theorem readPower (hn : Num W.env n) (hp : ∀ x, 0 < n x) :
    Num W.env (fun x ↦ 2^(Nat.log 2 (n x))) := readLevel hn hp true

end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
