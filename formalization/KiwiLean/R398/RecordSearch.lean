import KiwiLean.R398.TrialRecordMatch

/-! A fresh annular search retains its RSW lower bound even after
both an actual fixed exterior configuration record and the global
wired-to-target event have been conditioned on. The unexposed bits
are first handled by the product law, then Harris is applied to the
remaining increasing reach event. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory ProbabilityTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical
noncomputable section

def recordAtom (A : Set Site) (g : A → Bool) : Set Config :=
  {ω | project A ω = g}

theorem mem_recordAtom {A : Set Site} {g : A → Bool} {ω : Config} :
    ω ∈ recordAtom A g ↔ ∀ s : A, ω s = g s := by
  constructor
  · intro h s
    exact congrFun h s
  · intro h
    exact funext h

theorem recordAtom_local (A : Set Site) (g : A → Bool) : SiteLocal A (recordAtom A g) := by
  intro ω ν he
  simp only [mem_recordAtom]
  exact ⟨fun h s => (he s s.property).symm.trans (h s),
    fun h s => (he s s.property).trans (h s)⟩

theorem disjoint_recordAtom {A : Set Site} :
    Pairwise (Function.onFun Disjoint (recordAtom A)) := by
  intro g h ne
  exact Set.disjoint_left.mpr (fun x hx hy => ne (hx.symm.trans hy))

theorem iUnion_recordAtom (A : Set Site) : (⋃ g, recordAtom A g) = univ := by
  ext ω
  simp only [mem_univ,iff_true,mem_iUnion]
  exact ⟨project A ω,rfl⟩

def paintRecord {A : Set Site} (g : A → Bool) (ω : Config) : Config := fun x =>
  if hx : x ∈ A then g ⟨x,hx⟩ else ω x

theorem paintRecord_eq {A : Set Site} {g : A → Bool} {ω : Config}
    (hω : ω ∈ recordAtom A g) : paintRecord g ω = ω := by
  funext x
  by_cases hx : x ∈ A
  · simpa only [paintRecord,hx,dite_true] using ((mem_recordAtom.mp hω) ⟨x,hx⟩).symm
  · simp [paintRecord,hx]

theorem paintRecord_mono {A : Set Site} (g : A → Bool) : Monotone (paintRecord g) := by
  intro ω ν he x
  by_cases hx : x ∈ A
  · simp [paintRecord,hx]
  · simpa only [paintRecord,hx,dite_false] using he x

theorem paintRecord_local {A B : Set Site} {g : A → Bool} {G : Set Config}
    (loc : SiteLocal B G) : SiteLocal (B \ A) (paintRecord g ⁻¹' G) := by
  intro ω ν he
  apply loc
  intro x hx
  by_cases ha : x ∈ A
  · simp [paintRecord,ha]
  · simpa [paintRecord,ha] using he x ⟨hx,ha⟩

theorem paintRecord_preimage_eq {A B : Set Site} (disj : Disjoint A B)
    {g : A → Bool} {G : Set Config} (loc : SiteLocal B G) : paintRecord g ⁻¹' G = G := by
  ext ω
  apply loc
  intro x hx
  have ha : x ∉ A := fun h => Set.disjoint_left.mp disj h hx
  simp [paintRecord,ha]

/-- Probability of a test after fixing actual exterior bits. -/
theorem recordAtom_inter_real {A B : Set Site} {g : A → Bool} {G : Set Config}
    (fA : A.Finite) (fB : B.Finite) (loc : SiteLocal B G) :
    (siteLaw critical).real (recordAtom A g ∩ G) =
      (siteLaw critical).real (recordAtom A g) * (siteLaw critical).real (paintRecord g ⁻¹' G) := by
  have he : recordAtom A g ∩ G = recordAtom A g ∩ paintRecord g ⁻¹' G := by
    ext ω
    simp only [mem_inter_iff,mem_preimage]
    exact and_congr_right (fun h => by rw [paintRecord_eq h])
  rw [he,measureReal_def,measureReal_def,measureReal_def,← ENNReal.toReal_mul]
  exact congrArg ENNReal.toReal (local_independent fA (fB.subset sdiff_subset)
    (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx))
    (fun _ _ h => recordAtom_local A g h) (fun _ _ h => paintRecord_local loc h))

/-- Conditional RSW for an arbitrary increasing finite-cylinder event
on coordinates not already read. The only required probability input
is its ordinary, unconditioned RSW bound. -/
theorem fresh_search_probability {A B U : Set Site} {L : ℝ} {g : A → Bool}
    (fA : A.Finite) (fB : B.Finite) (fU : U.Finite)
    (disj : Disjoint A B) {G : Set Config} (lg : SiteLocal B G) (ug : IsUpperSet G)
    (pos : siteLaw critical (reach U L ∩ recordAtom A g) ≠ 0) :
    (siteLaw critical).real G ≤ ((reachLaw U L)[|recordAtom A g]).real G := by
  let μ := siteLaw critical
  let E := recordAtom A g
  let T := reach U L
  have mE := (recordAtom_local A g).measurableSet fA
  have mT := reach_measurable fU L
  have ht : SiteLocal U T := by intro ω ν h; simp [T,reach,wired_local h]
  have Epos : 0 < μ.real (T∩E) :=
    ENNReal.toReal_pos pos (measure_ne_top _ _)
  rw [reachLaw,cond_cond_eq_cond_inter mT mE]
  conv_rhs => rw [measureReal_def,cond_apply (mT.inter mE),
    ENNReal.toReal_mul,ENNReal.toReal_inv,mul_comm,← div_eq_mul_inv,← measureReal_def]
  change μ.real G ≤ μ.real ((T ∩ E) ∩ G)/μ.real (T∩E)
  apply (le_div_iff₀ Epos).mpr
  rw [show (T∩E)∩G = E∩(T∩G) by rw [inter_comm T E,inter_assoc],inter_comm T E,
    recordAtom_inter_real fA fU ht,recordAtom_inter_real fA (fU.union fB) (ht.inter lg),preimage_inter,
    paintRecord_preimage_eq disj lg]
  have hh := critical_harris (E := paintRecord g ⁻¹' T) (F := G) (fU.subset sdiff_subset) fB
    (fun a b h hab => reach_upper U L (paintRecord_mono g h) hab) ug (paintRecord_local ht) lg
  calc
    _ = μ.real E * (μ.real (paintRecord g ⁻¹' T) * μ.real G) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh measureReal_nonneg

def trialBand (n : ℕ) : Set Site :=
  {s | n/2 ≤ latticeDist 0 s ∧ s ∈ boxAround 0 n}

theorem trialBand_finite (n : ℕ) : (trialBand n).Finite :=
  (finite_boxAround 0 n).subset (fun _ hx => hx.2)

theorem trialBand_subset_box (n : ℕ) : trialBand n ⊆ boxAround 0 n := fun _ h => h.2

theorem trialBand_avoids_box {n r : ℕ} (h : r < n/2) :
    trialBand n ⊆ (boxAround 0 r)ᶜ := fun x hx hy =>
  (h.not_ge ((show n/2 ≤ latticeDist 0 x from hx.1).trans hy))

theorem trialLabel_band_local {n : ℕ} (C : AnnularCandidate (0:Site) n) :
    SiteLocal (trialBand n) (trialLabel C) := by
  intro ω ν he
  have hp (D : AnnularCandidate (0:Site) n) {x : Site} (hx : x ∈ D.boundary) : x ∈ trialBand n :=
    ⟨D.boundary_lower hx,D.boundary_subset_box hx⟩
  have hAvail : AnnularCandidate.available 0 n ω = AnnularCandidate.available 0 n ν := by
    ext D
    rw [AnnularCandidate.mem_available,AnnularCandidate.mem_available]
    exact ⟨fun h x hx => (he x (hp D hx)).symm.trans (h hx),
      fun h x hx => (he x (hp D hx)).trans (h hx)⟩
  change AnnularCandidate.select 0 n ω = some C ↔ AnnularCandidate.select 0 n ν = some C
  simp only [AnnularCandidate.select,hAvail]

theorem trialSuccess_band_local (n : ℕ) : SiteLocal (trialBand n) (trialSuccess n) := by
  intro ω ν he
  rw [trialSuccess_eq_union,mem_iUnion,mem_iUnion]
  exact exists_congr (fun C => trialLabel_band_local C he)

theorem search_trialSuccess {A U : Set Site} {L : ℝ} {g : A → Bool} {n : ℕ}
    (fA : A.Finite) (fU : U.Finite) (disj : Disjoint A (trialBand n))
    (pos : siteLaw critical (reach U L ∩ recordAtom A g) ≠ 0) :
    (siteLaw critical).real (trialSuccess n) ≤ ((reachLaw U L)[|recordAtom A g]).real (trialSuccess n) :=
  fresh_search_probability fA (trialBand_finite n) fU disj
    (trialSuccess_band_local n) (trialSuccess_upper n) pos

end
end KiwiLean.R398.Arm
