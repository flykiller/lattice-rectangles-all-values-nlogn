import SeedPipeline

noncomputable section
namespace Rectangles.Analysis.Line.Front
open Fixed ZTransform Seeds
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
variable {N : ℕ} {s : Tables}

-- A setup job is one series term, seed initialisation, squaring or export.
-- The two main transforms use a shared progression of length len m.
def jobs (N : ℕ) (s : Tables) :=
  let m := Final.capacity N
  let a := MainFFT.evaluate N m s.poles
  ZTransform.work N (assemble N m s) + setupJobs (high m) 2 +
    setupJobs (MainFFT.seedBits m) 1 + MainFFT.len m +
    a.loads + a.outputs + a.visits + (N+1)

def cells (N : ℕ) (s : Tables) :=
  let m := Final.capacity N
  let a := MainFFT.evaluate N m s.poles
  ZTransform.storage N (assemble N m s) + s.poles.low.size + s.poles.highOrder.size +
    s.poles.groups.size + MainFFT.len m + a.peak + (N+1)

theorem sizes (hn : 2 ≤ N) :
    let m := Final.capacity N
    m ≤ 2*N ∧ MainFFT.len m ≤ 16*N ∧ MainFFT.stages m ≤ precision N+3 ∧
    MainFFT.seedBits m ≤ 16*precision N+214 := by
  obtain ⟨hl,hu,_⟩ := Final.capacityBounds N
  have hp := Spread.padBounds (hn.trans hl)
  have he := Final.capacityPrecision N
  have hw := MainFFT.widthBound (Final.capacity N)
  simp only [MainFFT.sizeEq,Spread.size]
  omega

theorem jobBound (hn : 2 ≤ N) (h : valid (Final.capacity N) s) :
    jobs N s ≤ 1600*N*(precision N+1) := by
  have hc := (downstream hn h).2.2
  obtain ⟨hm,hl,hd,hb⟩ := sizes hn
  have hp := Final.capacityPrecision N
  have hg := hc.2.2.1
  unfold ZTransform.width at hg
  have hr := setupBound (high (Final.capacity N)) (le_refl 2)
  have ht := setupBound (MainFFT.seedBits (Final.capacity N)) (by decide : 1 ≤ 2)
  obtain ⟨_,ha,ho,_,hv⟩ := MainFFT.evaluateCounts (Final.capacityBounds N).1 s.poles
  have hu := Nat.mul_le_mul hd hl
  have hw := Nat.mul_le_mul (Nat.add_le_add_right hp 5) hm
  have h2 : 2 ≤ precision N := by
    by_contra! h
    have he : N+2 ≤ 2^precision N := Nat.le_pow_clog (by decide) _
    have ha : 2^precision N ≤ (2:ℕ)^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hx : 2*N ≤ N*precision N := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left N h2
  have hy := precisionSmall hn
  simp only [jobs,ha,ho]
  nlinarith only [hc.1,hr,ht,hg,hb,hl,hv,hu,hw,hx,hy,hn]

theorem cellBound (hn : 2 ≤ N) (h : valid (Final.capacity N) s) :
    cells N s ≤ 141*N+10 := by
  have hc := (downstream hn h).2.2.2.1
  obtain ⟨hm,hl,_,_⟩ := sizes hn
  obtain ⟨_,_,_,hp,_⟩ := MainFFT.evaluateCounts (Final.capacityBounds N).1 s.poles
  have hs := Nat.sqrt_le_self (Final.capacity N)
  simp only [cells,h.2.1,h.2.2.1,h.2.2.2.1]
  omega

theorem result (hn : 2 ≤ N) :
    let s := tables N
    correct N s ∧ jobs N s ≤ 1600*N*(precision N+1) ∧ cells N s ≤ 141*N+10 ∧
    ZTransform.contract N (assemble N (Final.capacity N) s) :=
  ⟨allCorrect N,jobBound hn (tablesOK hn),cellBound hn (tablesOK hn),downstream hn (tablesOK hn)⟩

end Rectangles.Analysis.Line.Front
