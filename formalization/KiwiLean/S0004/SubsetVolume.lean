import KiwiLean.S0004.Projection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.EquivFin

/-! True coordinate projection volumes indexed by finite subsets of the original
knots. All re-enumerations preserve product Lebesgue volume. -/
namespace KiwiLean.S0004
open Set MeasureTheory
open scoped Pointwise
variable {ι κ : Type*}

/-- The linear coordinate restriction, with a chosen enumeration. -/
noncomputable def restrictMap (e : κ → ι) : (ι → ℝ) →ₗ[ℝ] (κ → ℝ) where
  toFun y := fun j => y (e j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma continuous_restrictMap (e : κ → ι) : Continuous (restrictMap e) :=
  continuous_pi fun j => continuous_apply (e j)

/-- Volume of the orthogonal coordinate projection, with product Lebesgue measure
on precisely the retained coordinates (the empty projection lives in dimension zero). -/
noncomputable def projectionMass (K : Set (ι → ℝ)) (s : Finset ι) : ℝ :=
  volume.real (restrictMap (Subtype.val : s → ι) '' K)

lemma projectionMass_enum [Fintype κ] (s : Finset ι) (e : κ ≃ s) (K : Set (ι → ℝ)) :
    volume.real (restrictMap (fun j => (e j).val) '' K) = projectionMass K s := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : s => ℝ) e
  have hE : MeasurePreserving E volume volume := volume_measurePreserving_piCongrLeft _ _
  have he (y : ι → ℝ) : E (restrictMap (fun j => (e j).val) y) = restrictMap Subtype.val y := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    exact MeasurableEquiv.piCongrLeft_apply_apply e _ j
  have hI : E '' (restrictMap (fun j => (e j).val) '' K) = restrictMap Subtype.val '' K := by
    rw [Set.image_image]
    simp only [he]
  rw [projectionMass,← hI,measureReal_def,measureReal_def,E.image_eq_preimage_symm,hE.symm.measure_preimage_equiv]

lemma projectionMass_univ [Fintype ι] (K : Set (ι → ℝ)) :
    projectionMass K Finset.univ = volume.real K := by
  let e : ι ≃ (Finset.univ : Finset ι) :=
    ⟨fun i => ⟨i,Finset.mem_univ _⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  rw [← projectionMass_enum Finset.univ e K]
  change volume.real (id '' K) = _
  rw [Set.image_id]

variable [DecidableEq ι]

/-- Enumerate `insert i s` with the newly inserted coordinate in position zero
and any given enumeration of `s` as the tail. -/
noncomputable def insertEnumeration {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s)
    (e : Fin n ≃ s) : Fin (n+1) ≃ ↥(insert i s) := by
  let f : Fin (n+1) → ↥(insert i s) := Fin.cons ⟨i,Finset.mem_insert_self ..⟩
    (fun j => ⟨(e j).val,Finset.mem_insert_of_mem (e j).property⟩)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro j k
    refine Fin.cases ?_ (fun u => ?_) j <;> refine Fin.cases ?_ (fun v => ?_) k
    · intro _; rfl
    · intro hh
      have H : i = (e v).val := congrArg Subtype.val hh
      exact (hi (H ▸ (e v).property)).elim
    · intro hh
      have H : (e u).val = i := congrArg Subtype.val hh
      exact (hi (H ▸ (e u).property)).elim
    · intro hh
      have H : (e u).val = (e v).val := congrArg (fun z : ↥(insert i s) => z.val) hh
      exact congrArg Fin.succ (e.injective (Subtype.ext H))
  · rintro ⟨j,hj⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact ⟨0,rfl⟩
    · refine ⟨(e.symm ⟨j,hj⟩).succ,Subtype.ext ?_⟩
      change (e (e.symm ⟨j,hj⟩)).val = j
      exact congrArg Subtype.val (e.apply_symm_apply ⟨j,hj⟩)

@[simp] lemma insertEnumeration_zero {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s) (e : Fin n ≃ s) :
    ((insertEnumeration s i hi e) 0).val = i := rfl

@[simp] lemma insertEnumeration_succ {n : ℕ} (s : Finset ι) (i : ι) (hi : i∉s) (e : Fin n ≃ s) (j : Fin n) :
    ((insertEnumeration s i hi e) j.succ).val = (e j).val := rfl

variable {m k : ℕ}

/-- The profile that appears in the coordinate-square coefficient is exactly
chain volume, not the volume of some larger projection. -/
theorem projectionMass_polygonal (x x' : ℕ → ℝ) (hx : StrictMono x) (hx' : StrictMono x')
    (s : Finset (Fin m)) (e : Fin k ≃ s) (ha : x' 0=x 0) (hb : x' (k+1)=x (m+1))
    (hsite : ∀ i : Fin k, x' (i.val+1)=x ((e i).val.val+1)) (U : Fin m → ℝ)
    (hU₀ : ∀ i, 0 ≤ U i) (hU : ConcaveChain x U) :
    projectionMass (PolygonalPoly x U) s = volume.real (PolygonalPoly x' (fun i => U (e i).val)) := by
  rw [← projectionMass_enum s e]
  exact congrArg volume.real (polygonalPoly_project x x' hx hx' (fun i => (e i).val) ha hb hsite U hU₀ hU)

#print axioms projectionMass_polygonal
end KiwiLean.S0004
