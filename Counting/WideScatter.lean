import DigitList
import WideError

namespace Rectangles.Analysis.Spread.TwoPass
open Line Line.Fixed Line.ZTransform FastSieve Finset
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

-- One source gives an integer abscissa numerator, a positive denominator
-- and a shifted complex coefficient in units of 2^(-B).
structure Packet where
  a : ℤ
  d : ℤ
  z : VecZ

def bucket (L : ℕ) (u : Packet) (k : ℤ) := ((u.a/u.d+k) % (L:ℤ)).toNat

def addAt (j : ℕ) (v : VecZ) (s : Meter VecZ) : Meter VecZ :=
  ⟨s.data.setIfInBounds j (load s.data j + v),s.ticks+1⟩

def row (L B t : ℕ) (ks : List ℤ) (s : Meter VecZ) (u : Packet) :=
  let T := buildPair B t (u.a%u.d) u.d
  ks.foldl (fun r k => addAt (bucket L u k) (times u.z (atIndex B t T k,0)) r)
    (⟨s.data,s.ticks+2*(2*t)⟩ : Meter VecZ)

def scatter (L B t : ℕ) (ks : List ℤ) (us : List Packet) :=
  us.foldl (row L B t ks) (⟨Array.replicate L (0,0),L⟩ : Meter VecZ)

def finish (L H g : ℕ) (s : Meter VecZ) : Meter VecZ :=
  let D := (2:ℤ)^(g+(H+H))
  ⟨Array.ofFn (fun j : Fin L => shrink D (load s.data j.val)),s.ticks+L⟩

def offsets (t : ℕ) := (List.range (2*t)).map (fun i : ℕ => (i:ℤ)+1-t)

def widthZ (N : ℕ) :=
  let Q := 2^Nat.clog 2 N
  ((Q+5*N)*precision N+8*Q-1)/(8*Q)+20

def runColumn (N : ℕ) (us : List Packet) :=
  let t := widthZ N
  let g := 12*t+5*precision N+26
  let H := MainFFT.bits N+g
  let L := MainFFT.len N
  finish L H g (scatter L H t (offsets t) us)

def changes (s r : Meter VecZ) (cost : ℕ) (f : ℕ → VecZ) : Prop :=
  r.data.size = s.data.size ∧ r.ticks = s.ticks+cost ∧
  ∀ j < s.data.size, load r.data j = load s.data j + f j

theorem singleChange (b : ℕ) (v : VecZ) (s : Meter VecZ) :
    changes s (addAt b v s) 1 (fun j => if b=j then v else 0) := by
  refine ⟨Array.size_setIfInBounds,rfl,fun j hj => ?_⟩
  simp only [addAt,load,Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases h : b = j
  · subst b; simp [hj]
  · simp [h]

theorem manyChanges {α : Type} (step : Meter VecZ → α → Meter VecZ)
    (cost : ℕ) (f : α → ℕ → VecZ)
    (h : ∀ s a, changes s (step s a) cost (f a)) (s : Meter VecZ) (xs : List α) :
    changes s (xs.foldl step s) (xs.length*cost)
      (fun j => (xs.map (fun x => f x j)).sum) := by
  induction xs generalizing s with
  | nil => simp [changes]
  | cons a xs ih =>
    obtain ⟨ha,hb,hc⟩ := h s a
    obtain ⟨hd,he,hf⟩ := ih (step s a)
    simp only [List.foldl_cons,List.length_cons,List.map_cons,List.sum_cons,changes]
    refine ⟨hd.trans ha,by rw [he,hb,add_mul,one_mul]; omega,fun j hj => ?_⟩
    rw [hf j (by rwa [ha]),hc j hj,add_assoc]

def termAt (L B t : ℕ) (u : Packet) (k : ℤ) (j : ℕ) : VecZ :=
  if bucket L u k = j then
    times u.z (atIndex B t (buildPair B t (u.a%u.d) u.d) k,0)
  else 0

theorem rowSpec (L B t : ℕ) (ks : List ℤ) (s : Meter VecZ) (u : Packet) :
    changes s (row L B t ks s u) (2*(2*t)+ks.length)
      (fun j => (ks.map (fun k => termAt L B t u k j)).sum) := by
  let T := buildPair B t (u.a%u.d) u.d
  let step := fun (r : Meter VecZ) (k : ℤ) =>
    addAt (bucket L u k) (times u.z (atIndex B t T k,0)) r
  let r : Meter VecZ := ⟨s.data,s.ticks+2*(2*t)⟩
  obtain ⟨ha,hb,hc⟩ := manyChanges step 1 (termAt L B t u)
    (fun s k => singleChange _ _ s) r ks
  exact ⟨ha,hb.trans (by simp [r,add_assoc]),hc⟩

noncomputable section
open scoped Classical
variable {N : ℕ}

theorem offsetSum (t : ℕ) (f : ℤ → VecZ) :
    ((offsets t).map f).sum = ∑ k ∈ nodes t, f k := by
  have hn : (offsets t).Nodup := by
    unfold offsets
    exact List.nodup_range.map (by intro i j h; change (i:ℤ)+1-t = (j:ℤ)+1-t at h; omega)
  have he : (offsets t).toFinset = nodes t := by
    ext k
    simp only [offsets,List.mem_toFinset,List.mem_map,List.mem_range,nodes,mem_Icc]
    constructor
    · rintro ⟨i,hi,he⟩; omega
    · intro h
      exact ⟨(k+t-1).toNat,by omega,by omega⟩
  rw [← List.sum_toFinset f hn,he]

theorem ceilRatio (a b : ℕ) (hb : 0 < b) :
    (a+b-1)/b = ⌈(a:ℝ)/b⌉₊ := by
  let q := (a+b-1)/b
  have hr := Nat.mod_add_div' (a+b-1) b
  have hm := Nat.mod_lt (a+b-1) hb
  have hl : a ≤ q*b := by unfold q; omega
  have hu : q*b < a+b := by unfold q; omega
  apply le_antisymm
  · have hh := (div_le_iff₀ (by positivity : 0 < (b:ℝ))).mp (Nat.le_ceil ((a:ℝ)/b))
    have hh' : a ≤ ⌈(a:ℝ)/b⌉₊*b := by exact_mod_cast hh
    change q ≤ _
    by_contra! h
    have := Nat.mul_le_mul_right b (show ⌈(a:ℝ)/b⌉₊+1 ≤ q by omega)
    rw [add_mul,one_mul] at this
    omega
  · apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity : 0 < (b:ℝ))]
    exact_mod_cast hl

theorem widthEq (N : ℕ) : widthZ N = Safe.wideWidth N := by
  have hp : 0 < pad N := by unfold pad; positivity
  have hp' : (0:ℝ) < pad N := by exact_mod_cast hp
  change ((pad N+5*N)*precision N+8*pad N-1)/(8*pad N)+20 = _
  rw [ceilRatio _ _ (by positivity),Safe.wideWidth,width,fill]
  have h : (↑((pad N+5*N)*precision N):ℝ)/(↑(8*pad N:ℕ):ℝ) =
      (1+5*((N:ℝ)/pad N))*precision N/8 := by
    push_cast
    field_simp [hp'.ne']
  rw [h]

def raw (N B : ℕ) (u : Source → Packet) :=
  scatter (Line.MainFFT.len N) B (Safe.wideWidth N)
    (offsets (Safe.wideWidth N)) ((Digits.sources N).map u)

theorem scatterSpec (N B : ℕ) (u : Source → Packet) :
    let t := Safe.wideWidth N
    let L := Line.MainFFT.len N
    let r := raw N B u
    r.data.size = L ∧ r.ticks = L+(Spread.sources N).card*(6*t) ∧
    ∀ j < L, load r.data j = ∑ s ∈ Spread.sources N, ∑ k ∈ nodes t, termAt L B t (u s) k j := by
  intro t L r
  let ks := offsets t
  let z : Meter VecZ := ⟨Array.replicate L (0,0),L⟩
  have hz : z.data.size = L := Array.size_replicate
  have hn : ks.length = 2*t := by simp [ks,offsets]
  obtain ⟨ha,hb,hc⟩ := manyChanges (row L B t ks) (2*(2*t)+ks.length)
    (fun v j => (ks.map (fun k => termAt L B t v k j)).sum)
    (rowSpec L B t ks) z ((Digits.sources N).map u)
  refine ⟨ha.trans hz,hb.trans ?_,fun j hj => (hc j (by rwa [hz])).trans ?_⟩
  · have hc : (Digits.sources N).length = (Spread.sources N).card := by
      rw [← Digits.sourcesEq,List.toFinset_card_of_nodup (Digits.sourcesNodup N)]
    simp only [List.length_map,hc,hn,z,show 2*(2*t)+2*t = 6*t by omega]
  · have h0 : load z.data j = 0 := by
      simp [z,load,Array.getD_eq_getD_getElem?,hj]
    rw [← Digits.sourcesEq,List.sum_toFinset _ (Digits.sourcesNodup N)]
    simp only [h0,zero_add,List.map_map,Function.comp_def,ks,offsetSum]

end
end Rectangles.Analysis.Spread.TwoPass
