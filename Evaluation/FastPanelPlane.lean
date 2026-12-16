import FastPanelTable
import FastTableCore

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

abbrev Twin := VecZ × VecZ
abbrev Chart := Array (Array (Array Twin))

def write (N t d : ℕ) (f : ℕ → ℕ → Bool → ℕ → VecZ) : Chart :=
  Array.ofFn fun i : Fin (side N t) ↦
    Array.ofFn fun j : Fin (cols N t) ↦
      Array.ofFn fun k : Fin d ↦ Line.both fun b ↦ f i j b k

def get (A : Chart) (i j : ℕ) (b : Bool) (k : ℕ) : VecZ :=
  let v := ((A.getD i #[]).getD j #[]).getD k ((0,0),(0,0))
  if b then v.2 else v.1

theorem readBack {t : ℕ} (f : ℕ → ℕ → Bool → ℕ → VecZ) (hi : i < side N t)
    (hj : j < cols N t) (hk : k < d) (b : Bool) :
    get (write N t d f) i j b k = f i j b k := by
  simp only [get,write,tabGet _ _ hi,tabGet _ _ hj,tabGet _ _ hk]
  cases b <;> rfl

def build (N d B : ℕ) : Chart :=
  let T := weightsAt N d B
  write N (coarse N) d (fun i j b ↦ compute N d B T b (node N (coarse N) i j))

def sizeOK (A : Chart) (n m d : ℕ) :=
  A.size = n ∧ ∀ i < n, (A.getD i #[]).size = m ∧
    ∀ j < m, ((A.getD i #[]).getD j #[]).size = d

theorem shape (N t d : ℕ) (f : ℕ → ℕ → Bool → ℕ → VecZ) :
    sizeOK (write N t d f) (side N t) (cols N t) d := by
  refine ⟨Array.size_ofFn,?_⟩
  intro i hi
  simp only [write,tabGet _ _ hi,Array.size_ofFn,true_and]
  intro j hj
  rw [tabGet _ _ hj,Array.size_ofFn]

theorem stored (hn : 2 ≤ N) (hi : i < side N (coarse N))
    (hj : j < cols N (coarse N)) (hk : k < d) (b : Bool) (B : ℕ) :
    ‖unpack B (get (build N d B) i j b k) - coeff N b (center N (coarse N) i j) k‖ ≤
      stepSize B := by
  rw [build,readBack _ hi hj hk]
  exact precise hn hk b (nodeGood hn _ i j) (disk _ _ _) B

end Rectangles.Analysis.Digits.Fast.Panel
