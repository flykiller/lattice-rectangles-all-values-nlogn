import RoundBox
noncomputable section
namespace Rectangles.Analysis.Line.Words
open Far Safe Fixed Finset Build
open scoped Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
variable {N : ℕ} {z : Shape} {k : Key}

def makeSlot {n : ℕ} (a b : ℕ) (c : OrderCode) (F : FrameZ) (G : Fin n → FieldZ)
    (bits : ℕ) : Slot :=
  let p := (sortRun (gridBox a b) (surrogate b c)).out
  let q := (splitRow (Nodal.mark F) p 0).out
  let accum := fun i => scanZ (encode bits ∘ G i) p 0
  ⟨p.toArray,q.1.toArray,q.2.toArray,
    Array.ofFn fun i => ((accum i).map (unpack bits)).toArray⟩

theorem makeSlotEq {n : ℕ} (a b : ℕ) (c : OrderCode) (F : FrameZ) (G : Fin n → FieldZ)
    (bits : ℕ) (hg : ∀ r i, i ∈ permZ a b c → exactAt bits (G r i)) :
    makeSlot a b c F G bits = (buildSlot a b c F G).out := by
  have he (r) : (scanZ (encode bits ∘ G r) (permZ a b c) 0).map (unpack bits) =
      running (G r) (permZ a b c) 0 := by
    rw [scanEqZ _ _ _ (hg r),unpackZero]
  simp only [makeSlot,buildSlot,(sortSpec _ _).1,
    show sortedByZ (gridBox a b) (surrogate b c) = permZ a b c from rfl,he,
    (prefixSpec _ _ _).1]

def dataSlot (N : ℕ) (z : Shape) (k : Key) (c : OrderCode) : Slot :=
  let F := Build.frame N z k
  makeSlot (2^z.1) (2^z.2) c F (fields Q D (growthR N) F) (boxBits N)

theorem dataSlotEq (hz : z ∈ shapeCodes N) (hk : k ∈ keysZ N globalCap) (c : OrderCode) :
    let F := Build.frame N z k
    dataSlot N z k c = (buildSlot (2^z.1) (2^z.2) c F (fields Q D (growthR N) F)).out :=
  makeSlotEq _ _ _ _ _ _ (fun r _ hi => (fieldCap hz hk (permPoint z c hi) r).1)

end Rectangles.Analysis.Line.Words
