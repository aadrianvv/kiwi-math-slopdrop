module

public import KiwiLean.SpeyerP2bcSupport.P2bBoundedArrangement

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped Classical Topology BigOperators
variable {n : ℕ}

abbrev RawTropicalKey (n : ℕ) :=
  (Bool×Fin n×Fin n) ⊕ (Bool×Fin n)

noncomputable def rawWall (k : RawTropicalKey n) : XSpace n→ₗ[ℝ]ℝ :=
  match k with
  | .inl (_,i,j) => (LinearMap.proj j : XSpace n→ₗ[ℝ]ℝ)-LinearMap.proj i
  | .inr (_,j) => (LinearMap.proj j : XSpace n→ₗ[ℝ]ℝ)

def rawWallValue (w₁ w₂ l u : Fin n→ℝ) (k : RawTropicalKey n) : ℝ :=
  match k with
  | .inl (v,i,j) =>
    let w := if v then w₁ else w₂
    w i-w j
  | .inr (v,j) => if v then u j else l j

def rawBox (l u : Fin n→ℝ) : Set (XSpace n) := {p | ∀ i, p i∈Icc (l i) (u i)}

theorem rawBox_bounded (l u : Fin n→ℝ) : eulerBounded (rawBox l u) := by
  intro i
  refine ⟨⟨l i,?_⟩,⟨u i,?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩; exact (hp i).1
  · rintro _ ⟨p,hp,rfl⟩; exact (hp i).2

theorem rawBox_is_profile_union (w₁ w₂ l u : Fin n→ℝ) (p : XSpace n)
    (hp : p∈rawBox l u) :
    arrangementRegion rawWall (rawWallValue w₁ w₂ l u)
      (arrangementProfile rawWall (rawWallValue w₁ w₂ l u) p)⊆rawBox l u := by
  intro q hq j
  have U := hq (.inr (true,j))
  have L := hq (.inr (false,j))
  change signAt (q j-u j)=signAt (p j-u j) at U
  change signAt (q j-l j)=signAt (p j-l j) at L
  constructor
  · by_contra! h
    have H := (signAt_neg _).mpr (show q j-l j < 0 by linarith)
    rw [L] at H
    exact (by linarith [(hp j).1,(signAt_neg _).mp H] : False)
  · by_contra! h
    have H := (signAt_pos _).mpr (show 0 < q j-u j by linarith)
    rw [U] at H
    exact (by linarith [(hp j).2,(signAt_pos _).mp H] : False)

abbrev RawTropicalProfiles (w₁ w₂ l u : Fin n→ℝ) :=
  BoundedProfiles rawWall (rawWallValue w₁ w₂ l u) (rawBox l u)

noncomputable def rawProfileChart (w₁ w₂ l u : Fin n→ℝ) (s : RawTropicalProfiles w₁ w₂ l u) :
    EulerChart n :=
  boundedProfileChart rawWall (rawWallValue w₁ w₂ l u) (rawBox l u) (rawBox_bounded l u) s

noncomputable def rawChartWeight (w₁ w₂ l u : Fin n→ℝ) (s : RawTropicalProfiles w₁ w₂ l u) : ℚ :=
  (-1:ℚ)^(rawProfileChart w₁ w₂ l u s).dim

end KiwiLean.Speyer.Structure.Cells
