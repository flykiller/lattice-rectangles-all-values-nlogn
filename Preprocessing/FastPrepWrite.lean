import FastPrepBuild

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

def Address (X : Frame α) (n : α → ℕ) :=
  ∀ x, X.Sound x → base (X.N x) ≤ n x ∧ n x < X.space x

def putAt (X : Frame α) (n : α → ℕ) (f : α → ℤ) := fun x ↦ Function.update (X.data x) (n x) (f x)

theorem Matches.write (hm : X.Matches x M) (hs : X.Sound x)
    (h : X.Address n) (f : α → ℤ) :
    (X.change (X.putAt n f)).Matches x (Function.update M (n x) (f x:Word w)) := by
  have hn := hs.large
  have he := (baseAbove _).trans (h x hs).1
  refine ⟨?_,?_⟩
  · rw [Function.update_of_ne (by omega : 9 ≠ n x)]
    exact hm.input
  · intro i hi hx
    simp only [change,putAt]
    by_cases hz : i = n x
    · rw [hz,Function.update_self,Function.update_self]
    · rw [Function.update_of_ne hz,Function.update_of_ne hz]
      exact hm.data i hi hx

theorem read (h : X.Address n) (hn : Num X.world.env n) (hw : X.world.Narrow f)
    (he : ∀ x, X.Sound x → X.data x (n x) = f x) : Z X.world.env f := by
  apply World.Field.z _ hn
  refine ⟨hw,?_⟩
  intro x m w M hx
  obtain ⟨hs,rfl,hm⟩ := hx
  obtain ⟨hl,hr⟩ := h x hs
  exact ⟨hr,by rw [hm.data _ hl hr,he _ hs]⟩

theorem write (h : X.Address n) (hn : Num X.world.env n) (hf : Z X.world.env f) :
    X.Builds (X.putAt n f) (fun _ ↦ 1) := by
  obtain ⟨u,L,C,hu⟩ := (World.realize hn.val).build 20 le_rfl
  obtain ⟨z,R,D,hz⟩ := (World.realize hf).build 21 (by decide)
  refine ⟨u.seq (z.seq (put 20 21)),max L R,max C D,?_⟩
  intro x hs hl w a c s M hc g hr hm
  have ht := hs.large
  have hx : X.world.loaded x (X.space x) M := ⟨hs,rfl,hm⟩
  obtain ⟨y,T,b,hb,hb',hy,he,hk⟩ := hu x (show L ≤ X.N x by omega) (by omega) g hr hx
  obtain ⟨r,U,d,hd,hd',hr',he',hk'⟩ :=
    hz x (show R ≤ X.N x by omega) (by omega) g hy (X.world.keep le_rfl hx hk)
  have he₀ : U 20 = (n x:Word w) := by
    rw [hk' 20 (by decide) (Or.inl (by decide)),he,Int.cast_natCast]
  obtain ⟨lo,hi⟩ := h x hs
  obtain ⟨v,V,j,hv,hj,hv',rfl⟩ := putSpec (a := a) (c := c) ht hr'
    (by omega : 20 < X.N x) (by omega : 21 < X.N x) lo hi he₀
  refine ⟨_,_,_,hb.seq (hd.seq hv),?_,hv',?_⟩
  · rw [Nat.mul_one]
    exact Nat.add_le_add hb' (Nat.add_le_add hd' hj)
  · rw [he']
    exact ((hm.keep le_rfl hk ht).keep (by decide) hk' ht).write hs h f

end Frame
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
