import LocalRead
noncomputable section
namespace Rectangles.Analysis.Line
open Far Safe Finset _root_.Rectangles.Analysis.Tree
open scoped Classical
variable {N s d b r : ℕ}

structure Banks where
  high : Array (Array Stack)
  mid : Array (Array Stack)
  low : Array (Array Stack)

def buildBanks (N : ℕ) (w p : Bool) : Banks :=
  let L := balanced N
  ⟨buildRows N L.top (fun _ => 0) w p [L.leaf,L.mid,L.top],
   buildRows N L.mid (fun b => b/L.top*L.top) w p [L.leaf,L.mid],
   buildRows N L.leaf (fun b => b/L.mid*L.mid) w p [L.leaf]⟩

def rowSlots (T : Array (Array Stack)) := ∑ i ∈ range T.size, (T.getD i #[]).size
def bankSlots (T : Banks) := rowSlots T.high + rowSlots T.mid + rowSlots T.low

theorem bankLinear (hn : 2^32 ≤ N) (w p : Bool) :
    bankSlots (buildBanks N w p) ≤ 393216*N := by
  unfold bankSlots buildBanks rowSlots
  dsimp only
  rw [slotsExact,slotsExact,slotsExact]
  exact localTotal hn

def useBanks (N s : ℕ) (w p : Bool) (T : Banks) : Tables :=
  let L := balanced N
  ⟨cachedBlock N s L.top (fun _ => 0) w p T.high,
   cachedBlock N s L.mid (fun b => b/L.top*L.top) w p T.mid,
   cachedBlock N s L.leaf (fun b => b/L.mid*L.mid) w p T.low,
   fun e => terminalRead N s w p [] (start L.leaf e) e⟩

def localStore (N s : ℕ) (w p : Bool) := useBanks N s w p (buildBanks N w p)

theorem localPrefix (hn : 2 ≤ N) (hs : s < grid N) (w p : Bool) {e : ℕ} (he : e ≤ N.sqrt) :
    Tree.read (balanced N) (localStore N s w p) e =
    Tree.read (balanced N) (terminalStore N s w p) e := by
  let L := balanced N
  let q := Nat.clog 2 N.sqrt
  have ha := (startLe L.top e).trans he
  have hb := (startLe L.mid e).trans he
  have hc := (startLe L.leaf e).trans he
  have ht := dividesLocal (N:=N) (show L.top = 2^(4*q/5) by rfl)
  have hm := dividesLocal (N:=N) (show L.mid = 2^(3*q/5) by rfl)
  have hl := dividesLocal (N:=N) (show L.leaf = 2^(2*q/5) by rfl)
  have hd (m : ℕ) : m ∣ start m e := dvd_mul_left _ _
  have hx (i : ℕ) (hi : i ∈ [L.leaf,L.mid,L.top]) : i ∣ localScale N L.top := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    rcases hi with rfl|rfl|rfl
    · exact L.divides.trans (L.divides'.trans ht)
    · exact L.divides'.trans ht
    · exact ht
  have hy (i : ℕ) (hi : i ∈ [L.leaf,L.mid]) : i ∣ localScale N L.mid := by
    simp at hi
    rcases hi with rfl|rfl
    · exact L.divides.trans hm
    · exact hm
  have hz (i : ℕ) (hi : i ∈ [L.leaf]) : i ∣ localScale N L.leaf := by
    rw [List.mem_singleton.mp hi]; exact hl
  have h1 := cachedBlockEq hn hs L.topPos (fun _ => 0) w p _ hx ha (hd _) (scaleOnPath N ha).1
  have h2 := cachedBlockEq hn hs L.midPos (fun b => b/L.top*L.top) w p _ hy hb (hd _) (scaleOnPath N hb).2.1
  have h3 := cachedBlockEq hn hs L.pos (fun b => b/L.mid*L.mid) w p _ hz hc (hd _) (scaleOnPath N hc).2.2.1
  unfold Tree.read localStore useBanks terminalStore buildBanks
  dsimp only
  rw [h1,h2,h3]

end Rectangles.Analysis.Line
