import FastPrepCompute

namespace Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
open Rectangles.Paper
open scoped Fin.CommRing
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {w N m a c i j k : ℕ} {M T : Mem w} {s : Bank w}

namespace Cells.Setup
open Line Line.Fixed RegularCount Tensor

open Calc
variable {α β γ : Type} {X Y : Frame α} {x : α}
variable {f g : α → ℤ} {n p t r : α → ℕ} {v u : α → Image}

open World
namespace SeriesWork
variable {W : World α} {U : World β} {q : β → α}
variable {u₁ u₂ : Fragment} {P Q : Mem w → Prop}

theorem readLevel (hn : Num (env W) n) (hp : ∀ x, 0 < n x) (b : Bool) :
    Num (env W) (fun x ↦ atLevel b (n x)) := by
  obtain ⟨⟨D,hd⟩,d⟩ := realize hn.val
  apply Computes.z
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
    apply (once (levelRun (i:=k) g hR (by omega) hh (by rw [hv]; exact hp x))).seq
    rintro t T hT ⟨h₁,h₂,h₃⟩
    have ht : (T j).val = atLevel b (n x) := by
      rw [hv] at h₁ h₂
      cases b
      · exact h₁
      · exact h₂
    apply (once (moveWordSpec (i:=j) (j:=k) g hT hj (by omega))).weaken
    rintro U ⟨h₄,h₅⟩
    constructor
    · change U k = ((atLevel b (n x) : ℤ):Word w)
      rw [h₄,Int.cast_natCast,← ht,castVal]
    · intro l hl e
      rw [h₅ l (by omega),h₃ l (by omega) (by omega),hs l hl e]

theorem readLog (hn : Num (env W) n) (hp : ∀ x, 0 < n x) :
    Num (env W) (fun x ↦ Nat.log 2 (n x)) := readLevel hn hp false

theorem readPower (hn : Num (env W) n) (hp : ∀ x, 0 < n x) :
    Num (env W) (fun x ↦ 2^(Nat.log 2 (n x))) := readLevel hn hp true

theorem shift (hn : Num (env W) n) (hp : Scale.Sized W n) :
    Num (env W) (fun x ↦ 2^n x) := by
  obtain ⟨D,d⟩ := hp
  apply Computes.z
  refine ⟨⟨D,?_⟩,?_⟩
  · intro x hx
    exact TransferWidth.smallNat (Nat.pow_le_pow_right (by decide) (d x hx))
  · intro k hk
    obtain ⟨u,L,C,t⟩ := (realize hn.val).build k hk
    refine ⟨u.seq (Scale.oneShift k),max (k+1) L,max C (D+3),?_⟩
    intro x hL a c w m s M hC g hr h₁
    apply (t x (by omega) (by omega) g hr h₁).seq
    rintro r R hR ⟨he,hs⟩
    rw [Int.cast_natCast] at he
    have hw := g.room (World.precRoom (D:=D) g.large (by omega))
    have hi := d x g.large
    apply (once (Scale.shiftWorks (k := k) hR (by omega) (by omega) he)).weaken
    rintro T ⟨ht,hk'⟩
    exact ⟨ht.trans (Int.cast_natCast _).symm,hs.chain hk' le_rfl⟩


theorem clog (hn : Num (env W) n) :
    Num (env W) (fun x ↦ Nat.clog 2 (n x)) := by
  have t := (hn.sub (Num.const 2)).add (Num.const 1)
  have l := SeriesWork.readLog t (fun _ ↦ Nat.succ_pos _)
  apply (Num.select (hn.val.lt (Num.const 2).val) (Num.const 0) (l.add (Num.const 1))).eq
  intro x
  by_cases h : n x ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    simp only [Nat.cast_lt,ite_eq_left (by omega : n x < 2)]
  · rw [Scale.clogFormula (by omega : 1 < n x)]
    simp only [Nat.cast_lt,ite_eq_right (by omega : ¬n x < 2),show n x-2+1 = n x-1 by omega]

theorem sizedLog (hn : Num (env W) n) : Scale.Sized W (fun x ↦ Nat.clog 2 (n x)) := by
  obtain ⟨D,d⟩ := (realize hn.val).narrow
  refine ⟨D,?_⟩
  intro x hx
  have hh : |(n x:ℤ)| ≤ 2^(D*precision (W.N x)) := d x hx
  rw [abs_of_nonneg (by positivity)] at hh
  exact Nat.clog_le_of_le_pow (by exact_mod_cast hh)

theorem extraShift (hn : Num (env W) n) : Shift (env W) (fun x ↦ extra (n x)) := by
  have hu := ((Num.const 4).mul hn).add (Num.const 4)
  exact (shift (clog hu) (sizedLog hu)).val.eq
    (by intro; simp only [extra,Nat.cast_pow,Nat.cast_ofNat])

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
