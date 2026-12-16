import FastReadBundle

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

namespace Route
open Calc Level Line.Fixed
variable {N s d e : α → ℕ} {a b c : α → ℕ} {t : α → Tips} {z : α → Level.Job}

def JobView (W : World α) (z : α → Level.Job) : Prop :=
  ∃ (live row : α → Bool) (i : α → ℕ) (r : α → Row),
    (∀ x, z x = if live x then (if row x then .row (r x) else .one (i x)) else .empty) ∧
      Flag W.env live ∧ Flag W.env row ∧ Num W.env i ∧ LineData W.env r

theorem make (x : Z W.env f) (y : Z W.env g) (ha : Num W.env a)
    (hb : Num W.env b) (hc : Num W.env c) :
    LineData W.env (fun t ↦ makeRow (f t) (g t) (a t) (b t) (c t)) := by
  have u := (x.mul ha.val).round y
  have v := (x.mul hb.val).round y
  exact ⟨ha,hb.sub ha,(hc.sub ha).div (hb.sub ha),u,v.sub u⟩

theorem tasks (x : Z W.env f) (y : Z W.env g) (h : Codec.tips.view W t) :
    JobView W (fun q ↦ job (f q) (g q) (t q)) := by
  obtain ⟨live,row,a,b,c,he,hl,hr,ha,hb,hc⟩ := Codec.tipsCases h
  refine ⟨live,row,a,_,?_,hl,hr,ha,make x y ha hb hc⟩
  intro i
  simp only [he i]
  cases live i <;> cases row i <;> rfl

theorem mask {a : α → Bool} (h : Flag W.env a) (j : JobView W z) :
    JobView W (fun x ↦ if a x then z x else .empty) := by
  obtain ⟨live,row,i,r,he,hl,hr,hi,hv⟩ := j
  refine ⟨fun x ↦ a x && live x,row,i,r,?_,?_,hr,hi,hv⟩
  · intro x
    simp only [he x]
    by_cases h : a x = true <;> simp [h]
  · unfold Calc.Flag at h hl ⊢
    refine (h.mul hl).eq ?_
    intro x
    cases ha : a x <;> cases hb : live x <;> simp [ha,hb]

theorem translate (i : Num W.env e) (h : Codec.tips.view W t) :
    Codec.tips.view W (fun x ↦ Level.translate (e x) (t x)) := by
  obtain ⟨live,row,a,b,c,he,hl,hr,ha,hb,hc⟩ := Codec.tipsCases h
  have y := Codec.tips.select (b:=fun x ↦ row x = true) hr
    (many (i.add ha) (i.add hb) (i.add hc)) (one (i.add ha))
  apply Codec.tips.eq (Codec.tips.select (b:=fun x ↦ live x = true) hl y
    (Codec.tips.const W .empty))
  intro x
  simp only [he x]
  cases live x <;> cases row x <;> rfl

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
