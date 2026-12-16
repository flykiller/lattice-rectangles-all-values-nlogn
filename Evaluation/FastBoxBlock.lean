import FastRawBlock
import FastIndexSearch
import FastBlockCore
import FastBoxSearch
import FastBoxKey
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Build

noncomputable def restore (b : ℕ) (u : Block) : Slot :=
  ⟨u.order,u.ranks,u.reserved,u.sums.map (fun v => v.map (unpack b))⟩

theorem restoreEq (N : ℕ) (z : Shape) (k : Key) (c : OrderCode) :
    restore (Words.boxBits N) (rawBlock N z k c) = Words.dataSlot N z k c := by
  have mapOfFn {α β : Type} {n : ℕ} (f : Fin n → α) (g : α → β) :
      (Array.ofFn f).map g = Array.ofFn (fun i => g (f i)) := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp
  simp only [restore,rawBlock,Words.dataSlot,Words.makeSlot,mapOfFn,List.map_toArray]

theorem boundsEq (s : SliceZ) (c : OrderCode) (points : Array VecZ) :
    bounds s c points = Build.ranks s c points := by
  have he (e : ℤ) := rankEq (f:=fun i => decide (s.a*i.1+s.b*i.2 ≤ e))
    (P:=fun i => projZ s.a s.b i ≤ e) (fun _ => decide_eq_true_iff) points
  simp only [bounds,Build.ranks,he]

def residual (C : ChartZ) (h : Nodal.Address) (u : Block) : Tips :=
  Nodal.window (u.ranks.getD h.first 0) (u.ranks.getD h.stop 0)
    (fun k => (C.o.1+C.s.a*(u.reserved.getD k (0,0)).1+
      C.s.b*(u.reserved.getD k (0,0)).2).toNat)

theorem residualEq (C : ChartZ) (h : Nodal.Address) (u : Block) :
    residual C h u = Nodal.reservedRead C h u.ranks u.reserved := by
  simp only [residual,Nodal.reservedRead,idx,abscissa,projZ,add_assoc]

def read (h : Nodal.Address) (u : Block) (j : ℕ) : VecZ × VecZ :=
  let t := u.sums.getD j #[]
  (t.getD h.stop (0,0),t.getD h.first (0,0))

theorem readEq (b : ℕ) (h : Nodal.Address) (u : Block) (j : ℕ) :
    unpack b (read h u j).1 - unpack b (read h u j).2 =
    Nodal.cachedInterval h ((restore b u).sums.getD j #[]) := by
  have he : ((restore b u).sums.getD j #[]) = (u.sums.getD j #[]).map (unpack b) := by
    simp only [restore,Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases u.sums[j]? <;> simp
  have hf (a : Array VecZ) (i : ℕ) : (a.map (unpack b)).getD i 0 = unpack b (a.getD i (0,0)) := by
    simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
    cases a[i]? with
    | none => exact (unpackZero b).symm
    | some _ => rfl
  simp only [Nodal.cachedInterval,he,hf,read]

end Rectangles.Analysis.Digits.Fast.Box
