import CachedProgram

namespace Rectangles.Analysis.Digits.Memo
open Line Line.Fixed Line.ZTransform Spread Spread.TwoPass
set_option maxHeartbeats 650000
set_option maxRecDepth 8192

-- One precision level builds the clipped weights only once.
def totalAt (N B a : ℕ) (u : Array ℤ) : VecZ :=
  ZTransform.shrink (2^extra N.sqrt)
    (((List.range N.sqrt).map fun i =>
       if a ≤ N.sqrt+i then (u.getD i 0,(0:ℤ)) else (num 0).eval (B+extra N.sqrt)).sum)

def width (N : ℕ) := 2*N.sqrt+1
def plane (N B : ℕ) : Array VecZ :=
  let u := WindowDigits.clipped N (B+extra N.sqrt)
  Array.ofFn fun a : Fin (width N) => totalAt N B a.val u

def floorBits (N : ℕ) := MainFFT.bits N + (12*TwoPass.widthZ N+5*precision N+26)
def count (N : ℕ) := 128*(precision N+1)

structure Bank where
  caps : Array ℕ
  levels : Array (Thunk (Array VecZ))

def build (N : ℕ) : Bank :=
  ⟨Array.ofFn (fun a : Fin (width N) => (windowSum N a.val).bound),
   Array.ofFn (fun i : Fin (count N) => Thunk.mk fun _ => plane N (floorBits N+i.val))⟩

def window (N : ℕ) (t : Bank) (a : ℕ) : Code :=
  if a < width N then
    ⟨t.caps.getD a 0, fun B =>
      if floorBits N ≤ B ∧ B < floorBits N + count N then
        let z := t.levels.getD (B-floorBits N) (Thunk.mk fun _ => #[])
        z.get.getD a 0
      else (windowSum N a).eval B⟩
  else windowSum N a

theorem planeEq (N B a : ℕ) (ha : a < width N) :
    (plane N B).getD a 0 = (windowSum N a).eval B := by
  simp only [plane,Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left ha,Option.getD_some,
    windowSum,Digits.combine,List.length_range,totalAt]
  congr 2
  apply List.map_congr_left
  intro i _
  by_cases h : a ≤ N.sqrt+i <;> simp only [h,ite_true,ite_false,win,Array.getD_eq_getD_getElem?]

theorem windowEq (N : ℕ) : window N (build N) = windowSum N := by
  funext a
  rw [window]
  split
  · rename_i ha
    have hc : (build N).caps.getD a 0 = (windowSum N a).bound := by
      simp [build,Array.getD_eq_getD_getElem?,ha]
    rw [hc]
    suffices he : (fun B => if floorBits N ≤ B ∧ B < floorBits N + count N then
        ((build N).levels.getD (B-floorBits N) (Thunk.mk fun _ => #[])).get.getD a 0
      else (windowSum N a).eval B) = (windowSum N a).eval by
      rw [he]
    funext B
    split
    · rename_i h
      have hi : B-floorBits N < count N := by omega
      have hx : ((build N).levels.getD (B-floorBits N) (Thunk.mk fun _ => #[])).get = plane N B := by
        simp [build,Array.getD_eq_getD_getElem?,hi,Nat.add_sub_of_le h.1]
        rfl
      rw [hx,planeEq N B a ha]
    · rfl
  · rfl

theorem planeCount (N : ℕ) :
    (build N).levels.size = 128*(precision N+1) ∧ (build N).caps.size = 2*N.sqrt+1 ∧
    ∀ B, (plane N B).size = 2*N.sqrt+1 := by
  simp [build, plane, width, count]

end Rectangles.Analysis.Digits.Memo
