import FastPanelPower

namespace Rectangles.Analysis.Digits.Fast.Panel
open Line Line.Fixed Safe Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s j i k d K l r : ℕ} {c x y z : ℂ}

variable {g B H : ℕ}

def needed (N g B : ℕ) :=
  B + extra (shorter g) + extra (rangeBound N g + 1 + 1)

def preload (N g B : ℕ) := needed N g B + 4*shorter g + 9

structure Cache where
  bank : Single.Bank
  panel : Chart

def prepare (N g H : ℕ) : Cache := ⟨makeBank N H,layer N g H⟩

def tapped (N g H : ℕ) (A : Chart) (s j : ℕ) (b : Bool) (k : ℕ) :=
  limit (Single.frozen H (get A (row N (fine N) j) (col N (fine N) s j) b k))
    (rangeBound N g)

def item (N g H : ℕ) (C : Cache) (s j : ℕ) (b : Bool) (k : ℕ) :=
  Digits.mul (tapped N g H C.panel s j b k)
    (Digits.power (displacement N H C.bank s j) k)

def query (N g H : ℕ) (C : Cache) (s j : ℕ) (b : Bool) :=
  Digits.combine (List.range (shorter g)) (item N g H C s j b)

noncomputable def answer (N g s j : ℕ) (b : Bool) :=
  evaluate (shorter g) (shifted N g (row N (fine N) j) (col N (fine N) s j) b)
    (safePoint N s^j - atIndex N s j (fine N))

theorem tap (hn : 2^32 ≤ N) (hj : j ∈ indices N.sqrt) (ha : active N s j)
    (hk : k < shorter g) (b : Bool) (hb : B+2 ≤ H) :
    Tracked B (tapped N g H (layer N g H) s j b k)
      (shifted N g (row N (fine N) j) (col N (fine N) s j) b k) := by
  obtain ⟨hl,hr⟩ := indicesOK hn hj ha (fine N)
  exact Tracked.frozen (layerError hn hl hr hk b H) (shiftedBound hn hl hr b _ _) hb

theorem queryBound (N g H : ℕ) (C : Cache) (s j : ℕ) (b : Bool) :
    (query N g H C s j b).bound = shorter g * rangeBound N g := by
  exact Tracked.constBound _ (fun k _ ↦ by
    simp only [item,Digits.mul,tapped,limit,Tracked.powerBound,mul_one])

end Rectangles.Analysis.Digits.Fast.Panel
