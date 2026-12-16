import FastDirectionOrder
namespace Rectangles.Analysis.Digits.Fast.Direction
open Line Line.Fixed Safe Far Finset
open Nodal (orders)
open Series (Fraction asC)
open Parts (plus plusEq timesQ timesQEq minus minusEq integer integerEq dyadic dyadicEq powerQ powerQEq)
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
variable {N s a b c n i j k m q : ℕ}

open Build
variable {d D l r e : ℕ}

theorem getFn {α : Type} {n i : ℕ} (f : Fin n → α) (v : α) (hi : ¬ i < n) :
    (Array.ofFn f).getD i v = v := by
  simp [Array.getD,hi]

theorem planeCases {α : Type} (f : VecZ → α) (v : α) (k : VecZ) :
    Box.plane N (writePlane N globalCap f) v k = v ∨
    ∃ t, Box.plane N (writePlane N globalCap f) v k = f t := by
  have hh {r s : ℕ} (i j : ℕ) :
      let u := axisStore r fun x => axisStore s fun y => f (x,y)
      (u.getD i #[]).getD j v = v ∨ ∃ t, (u.getD i #[]).getD j v = f t := by
    dsimp only [axisStore]
    by_cases h : i < 2*r+1
    · rw [tabGet _ _ h]
      by_cases g : j < 2*s+1
      · rw [tabGet _ _ g]
        exact .inr ⟨_,rfl⟩
      · exact .inl (getFn _ _ g)
    · rw [getFn _ _ h]
      simp
  unfold Box.plane writePlane
  exact hh _ _

theorem keysCases (f : Key → Box.Rows) (k : Key) :
    Box.getKeys N (writeKeys N globalCap f) k = #[] ∨
    ∃ t, Box.getKeys N (writeKeys N globalCap f) k = f t := by
  unfold Box.getKeys writeKeys
  rcases planeCases (N:=N) (fun x => writePlane N globalCap fun y => f (x,y)) #[] k.1 with h|⟨t,h⟩
  · rw [h]
    simp [Box.plane]
  · rw [h]
    rcases planeCases (N:=N) (fun y => f (t,y)) #[] k.2 with g|⟨u,g⟩
    · exact .inl g
    · exact .inr ⟨(t,u),g⟩

theorem emptyFetch (a : ℕ) (c : OrderCode) : Box.fetch a #[] c = Box.empty := by
  simp [Box.fetch]

noncomputable def store (N : ℕ) (dirs : ℕ → ℕ → Array VecZ) :=
  Catalogue.bank Build.D Build.Q (Words.boxBits N) N dirs

noncomputable def pages (N : ℕ) (z : Shape) :=
  writeKeys N globalCap fun k =>
    Box.fill (2^z.1) (2^z.2) (Box.rawBlock N z k)

theorem readEq (N : ℕ) (z : Shape) (k : Key) (x y : ℤ) :
    Box.fetch (2^z.1) (Box.getKeys N (pages N z) k)
      (Box.code (2^z.1) x y (table (2^z.1) (2^z.2))) =
    Box.fetch (2^z.1) (Box.getKeys N (pages N z) k)
      (Box.code (2^z.1) x y (Box.angles (2^z.1) (2^z.2))) := by
  obtain ⟨hc,he,hf⟩ := codeSpec (2^z.1) (2^z.2) x y
  have ht := codeMem (2^z.1) (2^z.2) x y
  rw [Box.codeEq]
  unfold pages
  rcases keysCases (N:=N) (fun t => Box.fill (2^z.1) (2^z.2) (Box.rawBlock N z t)) k with h|⟨t,h⟩
  · rw [h,emptyFetch,emptyFetch]
  · rw [h,Box.fetchEq _ hc,Box.fetchEq _ ht]
    exact blockEq z t hc ht he hf

theorem pageCases (N : ℕ) (z : Shape) :
    Box.page (store N table) z = Box.page (store N Box.angles) z ∨
    (Box.page (store N table) z = ⟨table (2^z.1) (2^z.2),pages N z⟩ ∧
     Box.page (store N Box.angles) z = ⟨Box.angles (2^z.1) (2^z.2),pages N z⟩) := by
  unfold Box.page store Catalogue.bank Catalogue.bankFrom
  by_cases hx : z.1 < dimCount N
  · simp only [tabGet _ _ hx]
    by_cases hy : z.2 < dimCount N
    · simp only [tabGet _ _ hy,Catalogue.rowsEq,pages,Prod.mk.eta]
      split
      · exact .inr ⟨rfl,rfl⟩
      · exact .inl rfl
    · simp only [getFn _ _ hy, true_or]
  · simp only [getFn _ _ hx, true_or]

