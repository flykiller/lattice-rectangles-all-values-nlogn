import FastPrepSeed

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


variable {l D B : ℕ} {d : α → ℕ} {S : α → ℕ → Fin (l+1) → ℤ}
variable {u v : Fin (l+1) → ℤ} {fs : List (Formula (Fin (l+1)))}


theorem getResult {xs : List ℤ} {z : ℤ} (h : Batch.results M k xs) (hi : xs[i]? = some z) :
    decode (M (k+i)) = z := by
  induction xs generalizing k i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      have he : y = z := by simpa using hi
      exact h.1.trans he
    | succ i =>
      rw [show k+i.succ = k+1+i by omega]
      exact ih h.2 hi

def Loaded (M : Mem w) (k : ℕ) {l : ℕ} (u : Fin l → ℤ) :=
  ∀ i, decode (M (k+i.val)) = u i

theorem loadedOf {l : ℕ} {u : Fin l → ℤ} (h : Batch.results M k (List.ofFn u)) :
    Loaded M k u := by
  intro i
  exact getResult h (by simp)

def addr (k : ℕ) {l : ℕ} (i : Fin l) := k+i.val

theorem Loaded.inputs (h : Loaded M k u) (hk : 20 ≤ k) (hw : 0 < w) :
    Inputs (addr k) u (k+(l+1)) M := by
  intro i
  exact ⟨le_trans (by omega : 9 ≤ k) (Nat.le_add_right _ _),
    Nat.add_lt_add_left i.isLt _,stored hw (h i)⟩

def replaceAll (k : ℕ) {l : ℕ} (fs : List (Formula (Fin l))) :=
  (Batch.fragment (addr k) (k+l) fs).seq (transferWords l (k+l) k)

theorem transition (hk : 20 ≤ k) (g : Size N w a c) (h : Ready m N s M)
    (hi : Loaded M k u) (hv : Batch.valid u fs)
    (he : fs.map (Formula.eval u) = List.ofFn v)
    (hb : ∀ i, Width.Small (D*precision N) (u i))
    (hm : k+2*(l+1)+Batch.depth fs ≤ N) (hc : Batch.scale D fs + 3 ≤ c) :
    (replaceAll k fs).Works a c m N s M
      (fun T ↦ Loaded T k v ∧ Keeps N k M T) := by
  apply (Batch.place fs g h (hi.inputs hk g.positiveWidth) hv hb
    (by omega) (by omega) hc).seq
  rintro t T ht ⟨he',hs⟩
  rw [he] at he'
  have hu := loadedOf he'
  apply (transferSpec (d := l+1) (i := k+(l+1)) (j := k) g ht (by omega) le_rfl).weaken
  rintro R ⟨hr,hk'⟩
  refine ⟨?_,?_⟩
  · intro j
    rw [hr _ j.isLt]
    exact hu _
  · intro j hj d
    rw [hk' _ (by omega),hs _ hj (by omega)]

end SeriesWork
end Cells.Setup

end Rectangles.Analysis.Digits.Fast.CyclicRow.Ram.Flow
