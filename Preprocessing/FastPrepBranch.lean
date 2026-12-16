import FastPrepCounter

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

namespace Frame
variable {d : α → ℕ} {S : α → ℕ → Image} {cost uses : α → ℕ → ℕ}
  {guard body : Fragment} {L R C D : ℕ}

variable {b : α → Prop} [∀ x, Decidable (b x)]

theorem branchCost (u y z : Fragment) (a c t i j : ℕ)
    (hi : i ≤ u.cost a c) (hj : j ≤ y.cost a c*t ∨ j ≤ z.cost a c*t) :
    i+(23+(j+3)) ≤ (u.seq (chooseCode 20 y z)).cost a c*(t+1) := by
  simp only [Fragment.seq,chooseCode,Nat.mul_succ,Nat.add_mul]
  omega

theorem branch (h : Z X.world.env (fun x ↦ if b x then 1 else 0))
    (yes : (X.pull (Subtype.val (p := b))).Builds
      (fun x ↦ v x.val) (fun x ↦ t x.val))
    (no : (X.pull (Subtype.val (p := fun x ↦ ¬b x))).Builds
      (fun x ↦ v x.val) (fun x ↦ t x.val)) :
    X.Builds v (fun x ↦ t x+1) := by
  obtain ⟨u,L,C,hu⟩ := (World.realize h).build 20 le_rfl
  obtain ⟨y,R,D,hy⟩ := yes
  obtain ⟨z,Q,E,hz⟩ := no
  refine ⟨u.seq (chooseCode 20 y z),max L (max R Q),max C (max D E),?_⟩
  intro x hs hl w a c s M hc g hr hm
  obtain ⟨r,T,i,hi,hh,ht,he,hk⟩ := hu x (le_of_max_le_left hl)
    (le_of_max_le_left hc) g hr ⟨hs,rfl,hm⟩
  have hn := hs.large
  have hu' := loadAtSpec r T 0 ((show 20 < X.N x by omega).trans ht.space) ht.tables.room.fits
  let r' := set (scratch r 20) 0 (T 20)
  have ht' : Ready (X.space x) (X.N x) r' T :=
    ⟨⟨ht.regs.shift,ht.regs.mask,ht.regs.base⟩,ht.tables⟩
  have hm' := hm.keep le_rfl hk hs.large
  by_cases hx : b x
  · obtain ⟨q,U,j,hj,hj',hr',hp⟩ := hy ⟨x,hx⟩ ⟨hs.large,hs.room⟩
      (show R ≤ X.N x by omega) (by omega) g ht' ⟨hm'.input,hm'.data⟩
    have hu'' : (r' 0).val ≠ 0 := by
      change (T 20).val ≠ 0
      simp only [hx,↓reduceIte,Int.cast_one] at he
      rw [he,oneVal g.positiveWidth]
      decide
    have hq : Run (X.space x) (.cpu (.op .sub 3 3 3)) q U (gate q .sub 3 3 3) U 1 :=
      .cpu (.op ..)
    refine ⟨_,_,_,hi.seq (hu'.seq ((Run.take (r := 0) hu'' (hj.seq hq)).seq
      (.skip (clear q 3)))),?_,⟨⟨hr'.regs.shift,hr'.regs.mask,hr'.regs.base⟩,hr'.tables⟩,
      hp.input,hp.data⟩
    exact (show _ ≤ i+(23+(j+3)) by omega).trans
      (branchCost u y z a c (t x) i j hh (.inl hj'))
  · obtain ⟨q,U,j,hj,hj',hr',hp⟩ := hz ⟨x,hx⟩ ⟨hs.large,hs.room⟩
      (show Q ≤ X.N x by omega) (by omega) g ht' ⟨hm'.input,hm'.data⟩
    have hu'' : (r' 0).val = 0 := by
      change (T 20).val = 0
      simp only [hx,↓reduceIte,Int.cast_zero] at he
      rw [he]
      rfl
    have hd : (r' 3).val ≠ 0 := by
      change (wrap w 1).val ≠ 0
      rw [wrapEq,Nat.cast_one,oneVal g.positiveWidth]
      decide
    refine ⟨_,_,_,hi.seq (hu'.seq ((Run.skip (s := r') (r := 0) hu'').seq
      (.take (r := 3) hd hj))),?_,hr',hp.input,hp.data⟩
    exact (show _ ≤ i+(23+(j+3)) by omega).trans
      (branchCost u y z a c (t x) i j hh (.inr hj'))

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
