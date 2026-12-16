import FastTableCore
import FastReaderTypes
import RoundSlot
noncomputable section
namespace Rectangles.Analysis.Line.Build
open Finset Safe Far
open scoped Classical
variable {N A B M : ℕ} {α : Type}
set_option maxRecDepth 8192
abbrev Orders := Plane (Slot × Slot)

def readPlane (N M : ℕ) (t : Plane α) (a : α) (k : VecZ) :=
  let U := axisRead (wideRealZ * rad N^2 * fineZ N) t #[] k.1
  axisRead (wideZ M * (precision N+1) * fineZ N) U a k.2

theorem planeEq (f : VecZ → α) (a : α) {k : VecZ} (h : k ∈ alphabetZ N M) :
    readPlane N M (writePlane N M f) a k = f k := by
  obtain ⟨hl,hr⟩ := mem_product.mp h
  rw [readPlane,writePlane,axisExact _ _ hl,axisExact _ _ hr]

def readKeys (N M : ℕ) (t : Family α) (a : α) (k : Key) :=
  readPlane N M (readPlane N M t #[] k.1) a k.2

theorem keysEq (f : Key → α) (a : α) {k : Key} (h : k ∈ keysZ N M) :
    readKeys N M (writeKeys N M f) a k = f k := by
  obtain ⟨hl,hr⟩ := mem_product.mp h
  rw [readKeys,writeKeys,planeEq _ _ hl,planeEq _ _ hr]

def blank : Slot := ⟨#[],#[],#[],#[]⟩
def writeOrders (A B : ℕ) (f : OrderCode → Slot) : Orders :=
  Array.ofFn fun i : Fin (B+1) =>
    axisStore (A+1) fun j => both (fun b => f (((i.val:ℤ)+1,j),b))
def readOrders (A : ℕ) (t : Orders) (c : OrderCode) :=
  let v := t.getD (c.1.1-1).toNat #[]
  chooseBit (axisRead (A+1) v (blank,blank) c.1.2) c.2

theorem orderEq (f : OrderCode → Slot) {c : OrderCode} (h : c ∈ orderCodes A B) :
    readOrders A (writeOrders A B f) c = f c := by
  simp only [orderCodes,directions,mem_product,mem_Icc] at h
  have he : (c.1.1-1).toNat < B+1 := by omega
  have hy : c.1.2 ∈ axisZ (A+1) := by rw [axisZ,mem_Icc]; omega
  unfold readOrders writeOrders
  rw [tabGet _ _ he]
  dsimp only
  rw [axisExact _ _ hy,bitExact,show ((c.1.1-1).toNat:ℤ)+1 = c.1.1 by omega]

structure Page where
  directions : Array VecZ
  pages : Family Orders

abbrev Book := Plane Page
def makePage (N : ℕ) (z : Shape) : Page :=
  let a := 2^z.1
  let b := 2^z.2
  if (a+1)*(b+1) ≤ 192*rad N^2 then
    ⟨(dirRun a b).out,writeKeys N globalCap fun k =>
      writeOrders a b (Words.dataSlot N z k)⟩
  else ⟨#[],#[]⟩

def book (N : ℕ) : Book :=
  Array.ofFn fun i : Fin (dimCount N) =>
    Array.ofFn fun j : Fin (dimCount N) => makePage N (i.val,j.val)

def openPage (t : Book) (z : Shape) : Page :=
  (t.getD z.1 #[]).getD z.2 ⟨#[],#[]⟩

theorem openEq {z : Shape} (h : z ∈ shapeCodes N) :
    openPage (book N) z = makePage N z := by
  obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp h).1
  unfold openPage book
  rw [tabGet _ _ (mem_range.mp hx)]
  dsimp only
  rw [tabGet _ _ (mem_range.mp hy)]

def select (p : Page) (s : SliceZ) : OrderCode :=
  let d := if s.a = 0 then (1,(s.A:ℤ)+1)
    else lastGood p.directions tilt ((s.b:ℝ)/s.a) (1,-(s.A:ℤ)-1)
  (d,flipped s.a s.b)

def ranks (s : SliceZ) (c : OrderCode) (points : Array VecZ) : Nodal.Address :=
  let rank := fun e => binaryRank (fun i => projZ s.a s.b i ≤ e) points
  ⟨c,rank s.l,rank s.r⟩

def locate (N : ℕ) (t : Book) (s : SliceZ) (z : Shape) (k : Key) : Nodal.Address × Slot :=
  let page := openPage t z
  let c := select page s
  let T := readOrders s.A (readKeys N globalCap page.pages #[] k) c
  (ranks s c T.order,T)

theorem locateEq {s : SliceZ} {z : Shape} {k : Key}
    (hz : z ∈ shapeCodes N) (ha : s.A = 2^z.1) (hb : s.B = 2^z.2) (hk : k ∈ keysZ N globalCap) :
    locate N (book N) s z k = (Nodal.prepare s,concrete Q D (growthR N) s (frame N z k)) := by
  have hu := (mem_filter.mp hz).2
  rw [gridCard] at hu
  have hc : select (makePage N z) s = orderCode s.A s.B s.a s.b := by
    simp only [select,makePage,ite_eq_left hu,dirEq,orderCode,directionZ,chooseTilt,ha,hb]
  have ho := codeMem s.A s.B s.a s.b
  unfold locate
  rw [openEq hz]
  dsimp only
  rw [hc]
  simp only [makePage,ite_eq_left hu,keysEq _ _ hk]
  simp only [← ha,← hb,orderEq _ ho]
  rw [Words.dataSlotEq hz hk,← ha,← hb]
  unfold concrete
  simp only [slotEq]
  rfl
end Rectangles.Analysis.Line.Build
