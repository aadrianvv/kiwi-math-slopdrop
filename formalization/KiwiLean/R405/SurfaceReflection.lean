import KiwiLean.R405.ForwardStageDynamics

/-! # The real involution on the full forward germ surface
The quotient is the actual kernel of the pointed neighborhood-image filter, not
just the ambient value or a freely postulated Riemann surface automorphism. The
calculation works in sphere coordinates (finite points are never assumed). -/
namespace KiwiLean.R405
open Set Filter Function Topology

private def sameSheet {U : Type*} [TopologicalSpace U] (r : U ≃ₜ U) :
    (Σ _ : ℕ, U) ≃ₜ (Σ _ : ℕ, U) where
  toFun := fun x => ⟨x.1,r x.2⟩
  invFun := fun x => ⟨x.1,r.symm x.2⟩
  left_inv := by rintro ⟨i,z⟩; simp
  right_inv := by rintro ⟨i,z⟩; simp
  continuous_toFun := continuous_sigma fun _ => continuous_sigmaMk.comp r.continuous
  continuous_invFun := continuous_sigma fun _ => continuous_sigmaMk.comp r.symm.continuous

/-- Descend an ambient real symmetry through *all pointed-image identifications*.
No regularity or injectivity of any later sheet is assumed. The involution fixes
every marked parameter fixed by the given collar reflection. -/
theorem whole_surface_reflection {U Y : Type*} [TopologicalSpace U]
    (P : ℕ → U → Y) (r : U ≃ₜ U) (hr : Involutive r) (J : Y → Y)
    (hP : ∀ n z, P n (r z)=J (P n z)) :
    ∃ j : StageSurface P ≃ₜ StageSurface P, Involutive j ∧
      (∀ n z, j (stagePoint P n z)=stagePoint P n (r z)) ∧
      (∀ n z, r z=z → j (stagePoint P n z)=stagePoint P n z) := by
  let T := sameSheet r
  let data (w : Σ _ : ℕ, U) := Filter.map (stageTrace P) (𝓝 w)
  have he (w : Σ _ : ℕ, U) : data (T w) = Filter.map J (data w) := by
    change Filter.map (stageTrace P) (𝓝 (T w)) = Filter.map J (Filter.map (stageTrace P) (𝓝 w))
    rw [← T.map_nhds_eq w,Filter.map_map,Filter.map_map]
    exact Filter.map_congr (.of_forall fun v => hP v.1 v.2)
  have hres {v w : Σ _ : ℕ, U} (h : data v=data w) : data (T v)=data (T w) := by
    rw [he,he,h]
  let j : StageSurface P → StageSurface P := Quotient.map T (fun _ _ h => hres h)
  have hc : Continuous j :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (continuous_quotient_mk'.comp T.continuous)
  have hji : Involutive j := by
    intro w
    induction w using Quotient.inductionOn' with
    | _ v =>
      obtain ⟨n,z⟩ := v
      change stagePoint P n (r (r z))=stagePoint P n z
      rw [hr z]
  exact ⟨{ toEquiv := ⟨j,j,hji,hji⟩, continuous_toFun := hc, continuous_invFun := hc },
    hji,fun _ _ => rfl,fun n z hz => congrArg (stagePoint P n) hz⟩

/-- The actual swapped-conjugate symmetry of a forward orbit in a product.
The coordinate involution may be spherical conjugation, and the first map may
have poles. Both manifestations of the Jordan parameter are literally fixed. -/
theorem reflected_forward_pairs {U Z : Type*} [TopologicalSpace U]
    (r : U ≃ₜ U) (hr : Involutive r) (c : Z → Z) (hc : Involutive c)
    (f : Z → Z) (a : U → Z) :
    let s (z:U) := (a z,c (a (r z)))
    let A (p : Z × Z) := (f p.1, c (f (c p.2)))
    let P (n : ℕ) := A^[n] ∘ s
    ∃ j : StageSurface P ≃ₜ StageSurface P, Involutive j ∧
      (∀ n z, j (stagePoint P n z)=stagePoint P n (r z)) ∧
      (∀ n z, r z=z → j (stagePoint P n z)=stagePoint P n z) := by
  let s (z:U) := (a z,c (a (r z)))
  let A (p : Z × Z) := (f p.1, c (f (c p.2)))
  let J (p : Z × Z) := (c p.2,c p.1)
  have hcc (z:Z) : c (c z)=z := hc z
  apply whole_surface_reflection (fun n => A^[n] ∘ s) r hr J
  intro n z
  change A^[n] (s (r z))=J (A^[n] (s z))
  induction n with
  | zero => simp [s,J,hr z,hcc]
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih]
    simp [J,A,hcc]

#print axioms whole_surface_reflection
#print axioms reflected_forward_pairs
end KiwiLean.R405
