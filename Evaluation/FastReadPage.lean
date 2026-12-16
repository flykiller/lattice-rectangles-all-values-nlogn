import FastReadOrient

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
open Calc Level
variable {γ : Type} {d : Codec γ} {e : γ} {N s : α → ℕ} {u : α → VecZ}
variable {h : α → Level.Header} {C : α → ChartZ} {T : α → Box.Store}

theorem plane {t : α → Series.Counted (Build.Plane γ)}
    (z : (d.plane e).view W (fun x ↦ (t x).data)) (g : Codec.Sizes W N s)
    (hu : V W.env u) (deflt : γ) :
    d.view W (fun x ↦ (Level.plane (N x) (t x) (u x) deflt).data) := by
  let l := Num.const (E:=W.env) (4096*4096+1)
  have f := ((Num.const (4096*32+1)).mul (g.grid.radius.pow 2)).mul g.factor
  have b := (l.mul (g.grid.precision.add (Num.const 1))).mul g.factor
  exact Codec.two z (hu.re.add f.val).toNat (hu.im.add b.val).toNat deflt

theorem fetchC {r : α → Series.Counted Box.Rows} {q : α → OrderCode}
    (a : Num W.env n) (b : Codec.rows.view W (fun x ↦ (r x).data))
    (k : (Codec.vec.pair Codec.flag).view W q) :
    Codec.block.view W (fun x ↦ (Level.fetchC (n x) (r x) (q x)).data) := by
  have u : V W.env (fun x ↦ (q x).1) := k.1
  have i := (u.re.sub (Z.const 1)).toNat
  have j := (u.im.add (a.add (Num.const 1)).val).toNat
  let v := fun x ↦ (((r x).data.getD ((q x).1.1-1).toNat #[]).getD
    ((q x).1.2+((n x+1:ℕ):ℤ)).toNat (Box.empty,Box.empty))
  have t : (Codec.block.pair Codec.block).view W v :=
    Codec.two (d:=Codec.block.pair Codec.block) (a:=(Box.empty,Box.empty))
      b i j (Box.empty,Box.empty)
  exact Codec.block.select (b:=fun x ↦ (q x).2 = true)
    (v:=fun x ↦ (v x).2) (u:=fun x ↦ (v x).1) k.2 t.2 t.1

theorem pageC (t : Codec.boxes.view W T) (v : Codec.header.view W h) :
    Codec.page.view W (fun x ↦ (Level.pageC (T x) (h x).shape).data) :=
  Codec.two (a:=⟨#[],#[]⟩) (d:=Codec.page) (T:=T) t
    (n:=fun x ↦ (h x).shape.1) (p:=fun x ↦ (h x).shape.2) v.1.1 v.1.2 ⟨#[],#[]⟩

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
