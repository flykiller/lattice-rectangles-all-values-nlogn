import FastIndexSearch
import FastReaderCore
import FastBoxBlock
namespace Rectangles.Analysis.Digits.Fast.Box
open Line Line.Fixed Safe Far
set_option maxHeartbeats 180000
set_option maxRecDepth 8192
variable {N m s l r : ℕ} {C : ChartZ}

open Build
noncomputable def fill (A B : ℕ) (f : OrderCode → Block) : Rows :=
  Array.ofFn fun i : Fin (B+1) =>
    axisStore (A+1) fun j => Line.both (fun b => f (((i.val:ℤ)+1,j),b))

theorem fetchEq {A B : ℕ} (f : OrderCode → Block) {c : OrderCode} (h : c ∈ orderCodes A B) :
    fetch A (fill A B f) c = f c := by
  simp only [orderCodes,directions,Finset.mem_product,Finset.mem_Icc] at h
  have he : (c.1.1-1).toNat < B+1 := by omega
  have hy : c.1.2 ∈ axisZ (A+1) := by rw [axisZ,Finset.mem_Icc]; omega
  change chooseBit (axisRead (A+1) ((fill A B f).getD (c.1.1-1).toNat #[])
    (empty,empty) c.1.2) c.2 = _
  unfold fill
  rw [tabGet _ _ he]
  dsimp only
  rw [axisExact _ _ hy,bitExact,show ((c.1.1-1).toNat:ℤ)+1 = c.1.1 by omega]

theorem getKeysEq (f : Key → Rows) {k : Key} (h : k ∈ keysZ N globalCap) :
    getKeys N (writeKeys N globalCap f) k = f k :=
  by
    have hc : (4096*4096+1:ℕ) = wideZ globalCap := rfl
    have hx : (4096*32+1:ℕ) = wideRealZ := rfl
    have hr : Short.radius N = Line.rad N := rfl
    have he := Build.keysEq f #[] h
    simp only [Build.readKeys,Build.readPlane,axisRead,fineZ,precision] at he
    simpa only [getKeys,plane,hc,hx,hr] using he

noncomputable def model (N : ℕ) : Store :=
  Array.ofFn fun i : Fin (dimCount N) =>
    Array.ofFn fun j : Fin (dimCount N) =>
      let a := 2^i.val
      let b := 2^j.val
      if (a+1)*(b+1) ≤ 192*Line.rad N^2 then
        ⟨angles a b,writeKeys N globalCap fun k =>
          fill a b (rawBlock N (i.val,j.val) k)⟩
      else ⟨#[],#[]⟩

theorem pageEq {z : Shape} (h : z ∈ shapeCodes N) :
    page (model N) z =
    ⟨angles (2^z.1) (2^z.2),writeKeys N globalCap fun k =>
      fill (2^z.1) (2^z.2) (rawBlock N z k)⟩ := by
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp (Finset.mem_filter.mp h).1
  have hu := (Finset.mem_filter.mp h).2
  rw [gridCard] at hu
  unfold page model
  rw [tabGet _ _ (Finset.mem_range.mp hx)]
  dsimp only
  rw [tabGet _ _ (Finset.mem_range.mp hy)]
  simp only [ite_eq_left hu]

end Rectangles.Analysis.Digits.Fast.Box
