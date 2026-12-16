import FastReadRoute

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
open Calc Level Transfer
variable {N s d : α → ℕ} {u : α → Coeffs}

theorem cellCount (g : Grid W.env N s) (t : Num W.env d) :
    Z W.env (fun x ↦ Strip.cellCount (N x) (d x)) :=
  ((Z.const 16).mul g.root.val).mul t.val

theorem slope (g : Grid W.env N s) (t : Num W.env d) :
    Z W.env (fun x ↦ Strip.slopeNum (N x) (s x) (d x)) :=
  ((Z.const 2).mul ((g.sample.val.mul (cellCount g t)).div g.modulus)).add (Z.const 1)

theorem absc (g : Grid W.env N s) (t : Num W.env d) :
    Z W.env (fun x ↦ Level.absc (N x) (s x) (d x)) :=
  (((Z.const 2).mul g.sample.val).mul (cellCount g t)).sub ((slope g t).mul g.modulus)

theorem numerator (g : Grid W.env N s) (t : Num W.env d)
    (h : Codec.vecList.view W u) :
    V W.env (fun x ↦ Level.numerator (N x) (s x) (d x) (u x)) := by
  unfold Level.numerator terms
  apply V.sum
  intro i
  have v : V W.env (fun x ↦ (u x).getD i.val 0) :=
    Codec.atIndex (d:=Codec.vec) (e:=0) h (Num.const i.val) 0
  have z := ((absc g t).pow i.val).mul (g.modulus.pow (94-i.val))
  exact ⟨v.re.mul z,v.im.mul z⟩

def contribution (N s : ℕ) (u : Pile) (i : ℕ) :=
  let v := u.toArray.getD i (0,#[])
  Level.numerator N s v.1 v.2

def partialSum (N s : ℕ) (u : Pile) : ℕ → ℕ → VecZ
  | _,0 => 0
  | i,k+1 => if i < u.length then contribution N s u i + partialSum N s u (i+1) k else 0

theorem partialEq (N s : ℕ) (u : Pile) (h : u.length ≤ i+k) :
    partialSum N s u i k = (Level.combine N s (u.drop i)).data := by
  induction k generalizing i with
  | zero =>
    rw [partialSum,List.drop_eq_nil_of_le (by omega : u.length ≤ i)]
    rfl
  | succ k ih =>
    rw [partialSum]
    by_cases hi : i < u.length
    · rw [ite_eq_left hi,ih (by omega),List.drop_eq_getElem_cons hi]
      simp only [contribution,Array.getD_eq_getD_getElem?,List.getElem?_toArray,
        List.getElem?_eq_getElem hi,Option.getD_some]
      rfl
    · rw [ite_eq_right hi,List.drop_eq_nil_of_le (by omega : u.length ≤ i)]
      rfl

end Route
end Cells.World

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
