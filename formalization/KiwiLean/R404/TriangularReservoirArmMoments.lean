import KiwiLean.R404.TriangularReservoirResampling

/-! R404: FISHER (6) from a full-plane one-arm bound. The relevant
configuration may have rough wired boundary, but changed sites are
charged only to ordinary unforced arms. The left marginal is the
actual product interior law; core resampling need not be independent. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

theorem measurableSet_walk {Ω : Type*} [MeasurableSpace Ω] {U : Ω → Set Site}
    (hu : ∀ x, MeasurableSet {ω | x ∈ U ω}) (x y : Site) :
    MeasurableSet {ω | Walk (U ω) x y} := by
  let Paths (n : ℕ) := {u : Fin (n+1) → Site // u 0 = x ∧ u (Fin.last n) = y ∧
    ∀ i : Fin n, adjacent (u i.castSucc) (u i.succ)}
  let _ (n : ℕ) : Countable (Paths n) := Subtype.val_injective.countable
  have he : {ω | Walk (U ω) x y} =
      ⋃ n : ℕ, ⋃ u : Paths n, ⋂ j, {ω | u.val j ∈ U ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro hw
      obtain ⟨n,u,hx,hy,he,hu⟩ := hw.exists_path
      exact ⟨n,⟨u,hx,hy,he⟩,hu⟩
    · rintro ⟨n,u,huw⟩
      simpa only [u.property.1,u.property.2.1] using Walk.of_path u.val u.property.2.2 huw
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun u =>
    MeasurableSet.iInter fun j => hu (u.val j)

/-- Ordinary full-plane max-norm open arm, including the starting bit. -/
def fullPlaneArm (x : Site) (L : ℕ) : Set Config :=
  {ω | ∃ y, L ≤ latticeDist x y ∧ Walk (openSites ω) x y}

theorem measurableSet_fullPlaneArm (x : Site) (L : ℕ) :
    MeasurableSet (fullPlaneArm x L) := by
  have he : fullPlaneArm x L = ⋃ y : {y : Site // L ≤ latticeDist x y},
      {ω | Walk (openSites ω) x y.val} := by
    ext ω
    simp only [fullPlaneArm, mem_ofPred_eq, mem_iUnion]
    exact ⟨fun ⟨y,hy,hw⟩ => ⟨⟨y,hy⟩,hw⟩, fun ⟨y,hw⟩ => ⟨y.val,y.property,hw⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun y => measurableSet_walk
    (fun z => (measurableSet_singleton true).preimage (measurable_pi_apply z)) x y.val

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem measurableSet_interiorArm (i : ι) (x : Site) (L : ℕ) :
    MeasurableSet {bits : G.interior i → Bool | G.InteriorArm i bits x L} := by
  have he : {bits : G.interior i → Bool | G.InteriorArm i bits x L} =
      ⋃ y : {y : Site // L ≤ latticeDist x y}, {bits | Walk (G.openInterior i bits) x y.val} := by
    ext bits
    simp only [InteriorArm,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨y,hy,hw⟩ => ⟨⟨y,hy⟩,hw⟩, fun ⟨y,hw⟩ => ⟨y.val,y.property,hw⟩⟩
  rw [he]
  refine MeasurableSet.iUnion fun y => measurableSet_walk (fun z => ?_) x y.val
  by_cases hz : z ∈ G.interior i
  · have eq : {b : G.interior i → Bool | z ∈ G.openInterior i b} = {b | b ⟨z,hz⟩ = true} := by
      ext b
      change (∃ h : z ∈ G.interior i, b ⟨z,h⟩ = true) ↔ _
      exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hz,h⟩⟩
    rw [eq]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply _)
  · have eq : {b : G.interior i → Bool | z ∈ G.openInterior i b} = ∅ := by
      ext b
      simp [openInterior,hz]
    rw [eq]
    exact MeasurableSet.empty

theorem measurePreserving_restrictBits (i : ι) (p : Set.Icc (0 : ℝ) 1) :
    MeasurePreserving (fun ω : Config => G.restrictBits ω i) (siteLaw p) (G.interiorLaw i p) :=
  ⟨Measurable.of_eval fun _ => measurable_pi_apply _, Measure.infinitePi_map_restrict' _⟩

/-- A wired interior arm cannot be more likely than the ordinary
full-plane arm: forget the box constraint, not the forced boundary
condition, which is absent from both sides. -/
theorem interiorArm_le_fullPlane (i : ι) (p : Set.Icc (0 : ℝ) 1) (x : Site) (L : ℕ) :
    (G.interiorLaw i p).real {bits | G.InteriorArm i bits x L} ≤
      (siteLaw p).real (fullPlaneArm x L) := by
  rw [← (G.measurePreserving_restrictBits i p).map_eq,
    map_measureReal_apply (G.measurePreserving_restrictBits i p).measurable
      (G.measurableSet_interiorArm i x L)]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨y,hy,hw⟩
  exact ⟨y,hy,hw.mono (by intro z hz; obtain ⟨_,hz⟩ := hz; exact hz)⟩

theorem wiredMass_le_interior {i : ι} (hfin : (G.interior i).Finite)
    (bits : G.interior i → Bool) : G.wiredMass i bits ≤ (G.interior i).ncard :=
  Set.ncard_le_ncard (fun _ hx => hx.1) hfin

theorem wiredLoss_integrable {i : ι} (hfin : (G.interior i).Finite)
    (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool))) [IsFiniteMeasure γ] :
    Integrable (fun w : (G.interior i → Bool) × (G.interior i → Bool) =>
      (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ)) γ := by
  let W := (G.interior i → Bool) × (G.interior i → Bool)
  have h₁ : Measurable (fun w : W => (G.wiredMass i w.1 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((G.measurable_wiredMass hfin).comp measurable_fst)
  have h₂ : Measurable (fun w : W => (G.wiredMass i w.2 : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      ((G.measurable_wiredMass hfin).comp measurable_snd)
  apply (integrable_const ((G.interior i).ncard : ℝ)).mono' (h₁.sub h₂).aestronglyMeasurable
  apply ae_of_all
  intro w
  rw [Real.norm_eq_abs, abs_le]
  simp only [Pi.sub_apply]
  have hu : (G.wiredMass i w.1 : ℝ) ≤ (G.interior i).ncard := by exact_mod_cast G.wiredMass_le_interior hfin w.1
  have hv : (G.wiredMass i w.2 : ℝ) ≤ (G.interior i).ncard := by exact_mod_cast G.wiredMass_le_interior hfin w.2
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (G.wiredMass i w.1)],
    by linarith [Nat.cast_nonneg (α := ℝ) (G.wiredMass i w.2)]⟩

/-- The expected *difference*, not the expected wired mass. Taking an
upper arm estimate of order L^(−a), L comparable to t, and O(t²) sites
gives the upper cutoff in the manuscript. -/
theorem wiredLoss_mean_le_sum_fullPlaneArm {i : ι} (hfin : (G.interior i).Finite)
    (p : Set.Icc (0 : ℝ) 1) (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)))
    [IsProbabilityMeasure γ] (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    {D : Set Site} {center : Site} {inner outer L : ℕ}
    (hag : ∀ᵐ w ∂γ, ∀ a : G.interior i, a.val ∉ D → w.1 a = w.2 a)
    (hcore : ∀ a ∈ D, latticeDist center a ≤ inner)
    (hboundary : ∀ b ∈ G.boundary i, outer ≤ latticeDist center b)
    (hsep : inner + 2*L ≤ outer) :
    (∫ w, (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ) ∂γ) ≤
      ∑ x ∈ hfin.toFinset, (siteLaw p).real (fullPlaneArm x L) := by
  let W := (G.interior i → Bool) × (G.interior i → Bool)
  let A (x : Site) : Set W := {w | G.InteriorArm i w.1 x L}
  have hA (x : Site) : MeasurableSet (A x) :=
    (G.measurableSet_interiorArm i x L).preimage measurable_fst
  let f (x : Site) : W → ℝ := (A x).indicator (fun _ => 1)
  have hI (x : Site) : Integrable (f x) γ := (integrable_const _).indicator (hA x)
  have hsum : Integrable (fun w : W => ∑ x ∈ hfin.toFinset, f x w) γ :=
    integrable_finsetSum _ (fun x _ => hI x)
  have hcard (w : W) : (({x ∈ G.interior i | G.InteriorArm i w.1 x L}).ncard : ℝ) =
      ∑ x ∈ hfin.toFinset, f x w := by
    have he : {x ∈ G.interior i | G.InteriorArm i w.1 x L} =
        ↑(hfin.toFinset.filter fun x => G.InteriorArm i w.1 x L) := by
      ext x
      simp [hfin.mem_toFinset, and_comm]
    rw [he, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : G.InteriorArm i w.1 x L <;> simp [f,A,h]
  have hsumPoint (w : W) (hw : ∀ a : G.interior i, a.val ∉ D → w.1 a = w.2 a) :
      (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ) ≤ ∑ x ∈ hfin.toFinset, f x w := by
    have h := G.wiredMass_tsub_le_armCount hfin hw hcore hboundary hsep
    rw [← hcard]
    by_cases hle : G.wiredMass i w.2 ≤ G.wiredMass i w.1
    · exact_mod_cast h
    · have h' : (G.wiredMass i w.1 : ℝ) ≤ (G.wiredMass i w.2 : ℝ) := by exact_mod_cast (le_of_not_ge hle)
      exact (sub_nonpos.mpr h').trans (Nat.cast_nonneg _)
  calc
    _ ≤ ∫ w : W, ∑ x ∈ hfin.toFinset, f x w ∂γ :=
      integral_mono_ae (G.wiredLoss_integrable hfin γ) hsum (hag.mono hsumPoint)
    _ = ∑ x ∈ hfin.toFinset, γ.real (A x) := by
      rw [integral_finsetSum _ (fun x _ => hI x)]
      exact Finset.sum_congr rfl (fun x _ => integral_indicator_one (hA x))
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      have h := G.interiorArm_le_fullPlane i p x L
      rwa [← hfirst, map_measureReal_apply measurable_fst (G.measurableSet_interiorArm i x L)] at h

theorem wiredLoss_mean_le_oneArm {i : ι} (hfin : (G.interior i).Finite)
    (p : Set.Icc (0 : ℝ) 1) (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)))
    [IsProbabilityMeasure γ] (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    {D : Set Site} {center : Site} {inner outer L : ℕ} {u : ℝ}
    (hag : ∀ᵐ w ∂γ, ∀ a : G.interior i, a.val ∉ D → w.1 a = w.2 a)
    (hcore : ∀ a ∈ D, latticeDist center a ≤ inner)
    (hboundary : ∀ b ∈ G.boundary i, outer ≤ latticeDist center b)
    (hsep : inner + 2*L ≤ outer)
    (harm : ∀ x ∈ G.interior i, (siteLaw p).real (fullPlaneArm x L) ≤ u) :
    (∫ w, (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ) ∂γ) ≤
      ((G.interior i).ncard : ℝ) * u := by
  refine (G.wiredLoss_mean_le_sum_fullPlaneArm hfin p γ hfirst hag hcore hboundary hsep).trans ?_
  calc
    _ ≤ ∑ _x ∈ hfin.toFinset, u :=
      Finset.sum_le_sum fun x hx => harm x (hfin.mem_toFinset.mp hx)
    _ = _ := by simp [← Set.ncard_eq_toFinset_card _ hfin]

#print axioms measurableSet_fullPlaneArm
#print axioms interiorArm_le_fullPlane
#print axioms wiredLoss_mean_le_oneArm

end ReservoirGeometry
end KiwiLean.R404.Triangular
