import KiwiLean.R404.TriangularReservoirArmMoments

/-! R404: lower-gain geometry for FISHER (5). Full-plane long arms
from the core attach to any surrounding wired reservoir, while a
closed separator in the resampled colors blocks all core sites. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

/-- Count tested core vertices with ordinary full-plane arms. -/
def fullPlaneArmCount (A : Finset Site) (L : ℕ) (ω : Config) : ℕ :=
  (A.filter fun x => ω ∈ fullPlaneArm x L).card

namespace ReservoirGeometry

variable {ι : Type*} (G : ReservoirGeometry ι)

theorem mem_wiredCluster_of_fullPlaneArm {i : ι} {x : Site} {L : ℕ}
    (hx : x ∈ G.interior i) (hL : ∀ y ∈ G.interior i, latticeDist x y < L)
    {ω : Config} (harm : ω ∈ fullPlaneArm x L) :
    x ∈ G.wiredCluster i (G.restrictBits ω i) := by
  obtain ⟨y,hy,hw⟩ := harm
  rcases hw.stay_or_first_exit hx with hstay | ⟨u,v,hu,huv,_,hvi⟩
  · exact (not_lt_of_ge hy (hL y hstay.target_mem.2)).elim
  · have hb := G.separates i hu.target_mem.2 huv hvi
    have hu' : Walk (G.wiredSites i (G.restrictBits ω i)) x u :=
      hu.mono (by intro z hz; exact Or.inr ⟨hz.2,hz.1⟩)
    exact ⟨hx,v,hb,(hu'.tail huv (Or.inl hb)).symm⟩

def centralMass (i : ι) (A : Finset Site) (bits : G.interior i → Bool) : ℕ :=
  (A.filter fun x => x ∈ G.wiredCluster i bits).card

theorem fullPlaneArmCount_le_centralMass {i : ι} (A : Finset Site) (L : ℕ)
    (hA : ∀ x ∈ A, x ∈ G.interior i ∧ ∀ y ∈ G.interior i, latticeDist x y < L)
    (ω : Config) :
    fullPlaneArmCount A L ω ≤ G.centralMass i A (G.restrictBits ω i) := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxa,ha⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxa,G.mem_wiredCluster_of_fullPlaneArm
    (hA x hxa).1 (hA x hxa).2 ha⟩

/-- Geometric finite closed shield: every lattice edge escaping the
enclosed shadow must hit a closed interior site. The wired boundary
lies outside that shadow. A planar closed circuit is intended to
supply this certificate, not a statement about wired connectivity. -/
def ClosedShield (i : ι) (bits : G.interior i → Bool) (A : Finset Site) : Prop :=
  ∃ S : Set Site, (A : Set Site) ⊆ S ∧ Disjoint S (G.boundary i) ∧
    ∀ x ∈ S, ∀ y ∉ S, adjacent x y → ∃ hy : y ∈ G.interior i, bits ⟨y,hy⟩ = false

theorem not_mem_wiredCluster_of_shield {i : ι} {bits : G.interior i → Bool} {A : Finset Site}
    (h : G.ClosedShield i bits A) {x : Site} (hx : x ∈ A) :
    x ∉ G.wiredCluster i bits := by
  obtain ⟨S,hA,hB,hgate⟩ := h
  rintro ⟨_,c,hc,hw⟩
  have hc' : c ∉ S := fun hs => Set.disjoint_left.mp hB hs hc
  rcases hw.symm.stay_or_first_exit (hA hx) with hstay | ⟨u,v,hu,huv,hv,hvi⟩
  · exact hc' hstay.target_mem.2
  obtain ⟨hvi',hclosed⟩ := hgate u hu.target_mem.2 v hvi huv
  rcases hv with hb | ⟨_,hopen⟩
  · exact Set.disjoint_left.mp (G.boundary_visible i i) hb hvi'
  · rw [hclosed] at hopen
    contradiction

theorem wiredCluster_mono {i : ι} {old new : G.interior i → Bool}
    (h : ∀ a, new a = true → old a = true) :
    G.wiredCluster i new ⊆ G.wiredCluster i old := by
  rintro x ⟨hxi,c,hc,hw⟩
  refine ⟨hxi,c,hc,hw.mono ?_⟩
  rintro z (hB | ⟨hz,hnew⟩)
  · exact Or.inl hB
  · exact Or.inr ⟨hz,h _ hnew⟩

/-- Lower gain: on a monotone central resampling, every old core
attachment is lost when the new colors are shielded. -/
theorem centralMass_le_wiredLoss {i : ι} (hfin : (G.interior i).Finite)
    {old new : G.interior i → Bool} {A : Finset Site}
    (hm : ∀ a, new a = true → old a = true)
    (hs : G.ClosedShield i new A) :
    (G.centralMass i A old : ℝ) ≤ (G.wiredMass i old : ℝ) - (G.wiredMass i new : ℝ) := by
  have hW : (G.wiredCluster i old).Finite := hfin.subset fun _ hw => hw.1
  have hsub : (↑(A.filter fun x => x ∈ G.wiredCluster i old) : Set Site) ⊆
      G.wiredCluster i old \ G.wiredCluster i new := by
    intro x hx
    obtain ⟨hxa,hxo⟩ := Finset.mem_filter.mp hx
    exact ⟨hxo,G.not_mem_wiredCluster_of_shield hs hxa⟩
  have hd := Set.ncard_le_ncard hsub (hW.sdiff)
  rw [Set.ncard_coe_finset] at hd
  have hcard := Set.ncard_sdiff_add_ncard_of_subset (G.wiredCluster_mono hm) hW
  have hn : G.centralMass i A old + G.wiredMass i new ≤ G.wiredMass i old := by
    unfold centralMass wiredMass
    omega
  have hn' : (G.centralMass i A old : ℝ) + (G.wiredMass i new : ℝ) ≤ (G.wiredMass i old : ℝ) := by
    exact_mod_cast hn
  linarith

/-- Transfer a positive-probability ordinary arm-count lower event
to the actual resampling coupling. No positive chance of the lower
mass gain is assumed separately. -/
theorem wiredLoss_prob_ge_openArmCount {i : ι} (hfin : (G.interior i).Finite)
    (A : Finset Site) (L : ℕ)
    (hA : ∀ x ∈ A, x ∈ G.interior i ∧ ∀ y ∈ G.interior i, latticeDist x y < L)
    (p : Set.Icc (0 : ℝ) 1) (γ : Measure ((G.interior i → Bool) × (G.interior i → Bool)))
    [IsProbabilityMeasure γ] (hfirst : Measure.map Prod.fst γ = G.interiorLaw i p)
    (hmon : ∀ᵐ w ∂γ, ∀ a, w.2 a = true → w.1 a = true)
    (hshield : ∀ᵐ w ∂γ, G.ClosedShield i w.2 A) (s : ℝ) :
    (siteLaw p).real {ω | s ≤ (fullPlaneArmCount A L ω : ℝ)} ≤
      γ.real {w | s ≤ (G.wiredMass i w.1 : ℝ) - (G.wiredMass i w.2 : ℝ)} := by
  let W := (G.interior i → Bool) × (G.interior i → Bool)
  let E : Set (G.interior i → Bool) := {b | s ≤ (G.centralMass i A b : ℝ)}
  let _ : Finite (G.interior i) := hfin.to_subtype
  have he : MeasurableSet E := (measurableSet_le measurable_const
    (measurable_of_countable (fun b : G.interior i → Bool => (G.centralMass i A b : ℝ))))
  have heq : γ.real (Prod.fst ⁻¹' E) = (G.interiorLaw i p).real E := by
    rw [← hfirst, map_measureReal_apply measurable_fst he]
  calc
    _ ≤ (G.interiorLaw i p).real E := by
      rw [← (G.measurePreserving_restrictBits i p).map_eq,
        map_measureReal_apply (G.measurePreserving_restrictBits i p).measurable he]
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro ω hw
      have h := G.fullPlaneArmCount_le_centralMass A L hA ω
      exact (show s ≤ (fullPlaneArmCount A L ω : ℝ) from hw).trans (by exact_mod_cast h)
    _ = γ.real (Prod.fst ⁻¹' E) := heq.symm
    _ ≤ _ := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hmon,hshield] with w hm hs hw
      exact (show s ≤ (G.centralMass i A w.1 : ℝ) from hw).trans (G.centralMass_le_wiredLoss hfin hm hs)

#print axioms mem_wiredCluster_of_fullPlaneArm
#print axioms centralMass_le_wiredLoss
#print axioms wiredLoss_prob_ge_openArmCount

end ReservoirGeometry
end KiwiLean.R404.Triangular
