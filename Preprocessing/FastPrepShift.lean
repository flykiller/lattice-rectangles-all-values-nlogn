import FastPrepCeil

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

namespace Scale
variable {W : World α}


def oneShift (k : ℕ) : Fragment where
  code _ _ := loadAt 0 k ⋆ₘ .cpu (.op .shl 2 3 0) ⋆ₘ storeAt k
  cost _ _ := k+3+(1+(k+3))
  length _ _ _ := by rw [Code.len,Code.len,loadAtLen,storeAtLen,Code.len,Block.len]
  cubic _ := Cubic.const _

theorem shiftWorks (h : Ready m N s M) (hk : k < N) (hi : i < w) (he : M k = (i:Word w)) :
    (oneShift k).Works a c m N s M
      (fun T ↦ T k = ((2^i:ℕ):Word w) ∧ Keeps N k M T) := by
  let r := set (scratch s k) 0 (M k)
  let t := gate r .shl 2 3 0
  have ht := h.tables.room.fits
  have hr := loadAtSpec s M 0 (hk.trans h.space) ht
  have hu : Run m (.cpu (.op .shl 2 3 0)) r M t M 1 := .cpu (.op ..)
  have hp : t 2 = ((2^i:ℕ):Word w) := by
    change alu .shl (wrap w 1) (M k) = _
    rw [wrapEq,Nat.cast_one,he,power hi,Nat.cast_pow,Nat.cast_ofNat]
  have hw := storeAtSpec t M (hk.trans h.space) ht
  refine ⟨_,_,_,hr.seq (hu.seq hw),le_rfl,⟨⟨h.regs.shift,h.regs.mask,h.regs.base⟩,
    h.tables.below hk _⟩,?_,Keeps.single hk (fun _ _ d ↦ Function.update_of_ne d _ _)⟩
  rw [Function.update_self,hp]

def Sized (W : World α) (n : α → ℕ) :=
  ∃ D, ∀ x, 2^32 ≤ W.N x → n x ≤ D*precision (W.N x)

theorem shift (hn : Num W.env n) (hp : Sized W n) :
    Num W.env (fun x ↦ 2^n x) := by
  obtain ⟨D,d⟩ := hp
  apply World.Reads.z
  refine ⟨⟨D,?_⟩,?_⟩
  · intro x hx
    exact TransferWidth.smallNat (Nat.pow_le_pow_right (by decide) (d x hx))
  · intro k hk
    obtain ⟨u,L,C,t⟩ := (World.realize hn.val).build k hk
    refine ⟨u.seq (oneShift k),max (k+1) L,max C (D+3),?_⟩
    intro x hL a c w m s M hC g hr h₁
    apply (t x (by omega) (by omega) g hr h₁).seq
    rintro r R hR ⟨he,hs⟩
    rw [Int.cast_natCast] at he
    have hw := g.room (World.precRoom (D:=D) g.large (by omega))
    have hi := d x g.large
    apply (shiftWorks (k := k) hR (by omega) (by omega) he).weaken
    rintro T ⟨ht,hk'⟩
    exact ⟨ht.trans (Int.cast_natCast _).symm,hs.chain hk' le_rfl⟩

theorem nextPower (hn : Num W.env n) :
    Num W.env (fun x ↦ 2^Nat.clog 2 (n x)) := shift (ceilLog hn) (costOfLog hn)

end Scale
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
