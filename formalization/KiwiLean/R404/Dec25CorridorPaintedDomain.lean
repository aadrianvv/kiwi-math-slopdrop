import KiwiLean.R404.Dec25CorridorClippedPaint

/-! Literal deterministic color fills on the finite lattice. A paint is
a single Bernoulli color per marked axial square, not a resampling of
any of the shoulder sites. The decomposition is valid in arbitrary
domains; connectivity of clipped pieces is proved for the annular
windows used by the gate matrix. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set
open scoped Classical
open Corridor

def paintExterior (A:Finset Site)(r:ℕ):Set Site :=
  {z|∀i∈A,z∉boxAround i r}

def fixedCoat (A:Finset Site)(r:ℕ)(σ:A→Bool)(u:Config):Config:=fun z=>
  if z∈paintExterior A r then u z else
    decide (∃ i:A,z∈boxAround i.val r ∧ σ i = true)

def paintExteriorColor (A:Finset Site)(r:ℕ)(u:Config)(b:Bool)(D:Set Site):Set Site :=
  {z|z∈D ∧ z∈paintExterior A r ∧ u z=b}

def clippedPieces (A:Finset Site)(r:ℕ)(D:Set Site)(i:A):Set Site :=
  D∩boxAround i.val r

theorem hit_paint_unique {A:Finset Site}{r:ℕ}
    (apart:∀i j:A,i≠j→2*r<latticeDist i.val j.val){z:Site}{i j:A}
    (p:z∈boxAround i.val r)(q:z∈boxAround j.val r):i=j:=by
  by_contra n
  have far:=apart i j n
  have ft:=latticeDist_triangle i.val z j.val
  rw [latticeDist_comm z j.val] at ft
  change latticeDist i.val z≤r at p
  change latticeDist j.val z≤r at q
  omega

theorem fixedCoat_inside {A:Finset Site}{r:ℕ}(σ:A→Bool)(u:Config)
    (apart:∀i j:A,i≠j→2*r<latticeDist i.val j.val){z:Site}{i:A}
    (p:z∈boxAround i.val r):fixedCoat A r σ u z=σ i:=by
  have off:z∉paintExterior A r:=fun h=>h i.val i.property p
  have E:(∃j:A,z∈boxAround j.val r ∧ σ j=true) ↔ σ i=true:=by
    constructor
    · rintro ⟨j,hj,h⟩
      rwa [hit_paint_unique apart hj p] at h
    · exact fun h=>⟨i,p,h⟩
  simp only [fixedCoat,ite_eq_right off,E]
  cases σ i <;> rfl

theorem fixedCoat_color_in_domain {A:Finset Site}{r:ℕ}(σ:A→Bool)(u:Config)(b:Bool)(D:Set Site)
    (apart:∀i j:A,i≠j→2*r<latticeDist i.val j.val):
    {z|z∈D ∧ fixedCoat A r σ u z=b} =
    paintExteriorColor A r u b D ∪ ⋃i:A,⋃(_ : σ i=b),clippedPieces A r D i:=by
  ext z
  change (z∈D ∧ fixedCoat A r σ u z=b) ↔
    (z∈D ∧ z∈paintExterior A r ∧ u z=b) ∨ z∈⋃i:A,⋃(_ : σ i=b),clippedPieces A r D i
  constructor
  · rintro ⟨hd,color⟩
    by_cases hz:z∈paintExterior A r
    · exact .inl ⟨hd,hz,by simpa only [fixedCoat,ite_eq_left hz] using color⟩
    · change ¬∀i∈A,z∉boxAround i r at hz
      push Not at hz
      obtain ⟨i,hi,hit⟩:=hz
      let v:A:=⟨i,hi⟩
      have inside:z∈boxAround v.val r:=hit
      have key:=fixedCoat_inside σ u apart inside
      exact .inr (mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨key.symm.trans color,hd,inside⟩⟩)
  · rintro (⟨d,out,c⟩|inP)
    · exact ⟨d,by simpa only [fixedCoat,ite_eq_left out] using c⟩
    obtain ⟨i,yes⟩:=mem_iUnion.mp inP
    obtain ⟨col,d,hit⟩:=mem_iUnion.mp yes
    exact ⟨d,(fixedCoat_inside σ u apart hit).trans col⟩

/-- The distinguished clipped piece is empty; all the others are
coordinate rectangles. Empty pieces require no auxiliary seed point. -/
theorem annular_pieces_connected {A:Finset Site}{r t s:ℕ}{c:Site}(mem:c∈A)(rs:r≤s)
    (sep:∀i j:A,i≠j → (r+s) < latticeDist i.val j.val) (i:A)
    {x y:Site}(hx:x∈clippedPieces A r (boxAround c t \ boxAround c s) i)
    (hy:y∈clippedPieces A r (boxAround c t \ boxAround c s) i):
    Walk (clippedPieces A r (boxAround c t \ boxAround c s) i) x y:=by
  let v:A:=⟨c,mem⟩
  by_cases eq:v=i
  · subst i
    exact False.elim (hx.1.2 ((show latticeDist c x≤r from hx.2).trans rs))
  · exact punctured_paint_connected (sep v i eq) hx hy

#print axioms fixedCoat_color_in_domain
#print axioms annular_pieces_connected
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
end
