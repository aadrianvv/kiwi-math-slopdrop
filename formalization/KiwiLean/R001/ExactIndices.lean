import KiwiLean.R001.GlobalCounts
import Mathlib.Algebra.GCDMonoid.Finset

/-! The nonsymmetric existence half of R001, including exact indices in
every dimension. Coefficient fluctuations are specified on nonnegative
dilations; a centered integer-periodic profile restricts to this input. -/
namespace KiwiLean.R001
open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

private theorem residue_denominator_dvd (p r k : ℕ) (hp : 0 < p) :
    p / p.gcd r ∣ k ↔ p ∣ r*k := by
  let g := p.gcd r
  let a := p/g
  let b := r/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have ha : g*a = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p r)
  have hb : g*b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right p r)
  have hab : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  change a ∣ k ↔ p ∣ r*k
  conv_rhs => rw [← ha,← hb,mul_assoc,Nat.mul_dvd_mul_iff_left hg]
  exact ⟨fun h ↦ h.trans (dvd_mul_left k b),fun h ↦ hab.dvd_of_dvd_mul_left h⟩

private theorem forced_face_nonempty {J : Type*} {F : Set (J → ℝ)}
    (p : ℕ) (hp : 0 < p)
    (h : ∀ k : ℕ, 0 < k → (
      (∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)) ↔ p ∣ k)) :
    F.Nonempty := by
  obtain ⟨z,hz⟩ := (h p hp).mpr (dvd_refl _)
  by_contra! hF
  simp [hF,← SetLike.mem_coe,AffineSubspace.bot_coe] at hz

private theorem full_dimensional_span_lattice {J : Type*} [Fintype J] {F : Set (J → ℝ)}
    (hn : F.Nonempty) (hf : Module.finrank ℝ (affineSpan ℝ F).direction = Fintype.card J)
    (k : ℕ) (hk : 0 < k) :
    ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F) := by
  have hd : (affineSpan ℝ F).direction = ⊤ := Submodule.eq_top_of_finrank_eq
    (hf.trans (Module.finrank_pi ℝ).symm)
  obtain ⟨x,hx⟩ := hn
  have ht : affineSpan ℝ F = ⊤ :=
    (AffineSubspace.eq_iff_direction_eq_of_mem (subset_affineSpan ℝ _ hx)
      (AffineSubspace.mem_top ..)).mpr (by simpa only [AffineSubspace.direction_top] using hd)
  let f : (J → ℝ) →ᵃ[ℝ] (J → ℝ) := ((k:ℝ) • LinearMap.id).toAffineMap
  have hs : Function.Surjective f := by
    intro x
    refine ⟨(k:ℝ)⁻¹ • x,?_⟩
    change (k:ℝ) • ((k:ℝ)⁻¹ • x) = x
    rw [smul_smul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne'),one_smul]
  refine ⟨0,?_⟩
  change castPoint 0 ∈ affineSpan ℝ (f '' F)
  rw [← AffineSubspace.map_span f,ht,AffineMap.map_top_of_surjective f hs]
  trivial

/-- All exposed faces of a given dimension have lattice points in their
dilated affine spans. -/
def AllFacesMeetLattice {J : Type*} (K : Set (J → ℝ)) (i k : ℕ) : Prop :=
  ∀ F : Set (J → ℝ), IsExposed ℝ K F → F.Nonempty →
    Module.finrank ℝ (affineSpan ℝ F).direction = i →
    ∃ z : J → ℤ, castPoint z ∈ affineSpan ℝ ((fun x ↦ (k:ℝ) • x) '' F)

/-- Existence with all exact face indices for prescribed centered coefficient
functions, on a convex rational polytope without a symmetry requirement.
Here the ambient dimension is d+1, the leading index is 1, and the active
fractional denominators of the sawtooth sum have lcm equal to m d. -/
theorem convex_prescription_exact_indices_mode (b : Bool) (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (htop : m (d+1) = 1)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Finset.Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Finset.Ico 1 (m d), c r * facetFraction (m d) r k)
    (hactive : ((Finset.Ico 1 (m d)).filter (fun r ↦ 0 < c r)).lcm
      (fun r ↦ m d / (m d).gcd r) = m d) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (B : ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (b = true → ∃ w : HostAxis (d-1) → ℤ, centralReflect (2 • w) '' K = K) ∧
      (∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (N:ℚ) * (∑ j ∈ range (d+1), (k:ℚ)^j * target j k)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice K i k ↔ m i ∣ k) := by
  obtain ⟨K,B,N,hK,hcv,hi,hN,hsym,hcount,hw,hcut,hupper⟩ :=
    convex_count_with_index_witnesses_mode b d hd m hm chain target hperiod hzero hhigh c hc hfacet
  refine ⟨K,B,N,hK,hcv,hi,hN,hsym,hcount,?_⟩
  intro i hi k hk
  by_cases ht : i = d+1
  · subst i
    rw [htop]
    refine ⟨fun _ ↦ one_dvd k,fun _ F _ hn hdim ↦ ?_⟩
    have hcJ : Fintype.card (HostAxis (d-1)) = d+1 := by simp [HostAxis]; omega
    exact full_dimensional_span_lattice hn (hdim.trans hcJ.symm) k hk
  have hid : i ≤ d := by omega
  refine ⟨fun h ↦ ?_,fun h F hF hn hdim ↦ hupper i hid F hF hn hdim k h⟩
  by_cases ht : i = d
  · subst i
    rw [← hactive,Finset.lcm_dvd_iff]
    intro r hr
    obtain ⟨hr,hrpos⟩ := mem_filter.mp hr
    obtain ⟨F,hF,hdim,hidx⟩ := hcut r hr hrpos
    have hn : F.Nonempty := by
      obtain ⟨z,hz⟩ := (hidx (m d) (hm d)).mpr (dvd_mul_left _ _)
      by_contra! hF0
      simp [hF0,← SetLike.mem_coe,AffineSubspace.bot_coe] at hz
    exact (residue_denominator_dvd _ _ _ (hm d)).mpr ((hidx k hk).mp (h F hF hn hdim))
  · by_cases hlo : 2 ≤ m i
    · obtain ⟨F,hF,hdim,hidx⟩ := hw i (by omega) hlo
      exact (hidx k hk).mp (h F hF (forced_face_nonempty (m i) (hm i) hidx) hdim)
    · have eq : m i = 1 := by have := hm i; omega
      exact eq ▸ one_dvd k

/-- The non-symmetry mode, retaining the original interface. -/
theorem convex_prescription_exact_indices (d : ℕ) (hd : 0 < d)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j) (htop : m (d+1) = 1)
    (chain : ∀ j i, j ≤ i → m i ∣ m j)
    (target : Profile) (hperiod : ∀ j, Function.Periodic (target j) (m j))
    (hzero : ∀ j, target j 0 = 0) (hhigh : ∀ j, d < j → target j = 0)
    (c : ℕ → ℚ) (hc : ∀ r ∈ Finset.Ico 1 (m d), 0 ≤ c r)
    (hfacet : ∀ k, target d k = -∑ r ∈ Finset.Ico 1 (m d), c r * facetFraction (m d) r k)
    (hactive : ((Finset.Ico 1 (m d)).filter (fun r ↦ 0 < c r)).lcm
      (fun r ↦ m d / (m d).gcd r) = m d) :
    ∃ (K : Set (HostAxis (d-1) → ℝ)) (B : ℚ[X]) (N : ℕ),
      IsRationalPolytope K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧ 0 < N ∧
      (∀ k : ℕ, 0 < k → ((dilatedLattice k K).ncard:ℚ) = B.eval (k:ℚ) +
        (N:ℚ) * (∑ j ∈ range (d+1), (k:ℚ)^j * target j k)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice K i k ↔ m i ∣ k) := by
  obtain ⟨K,B,N,hK,hcv,hi,hN,_,hcount,hidx⟩ :=
    convex_prescription_exact_indices_mode false d hd m hm htop chain target hperiod hzero hhigh c hc hfacet hactive
  exact ⟨K,B,N,hK,hcv,hi,hN,hcount,hidx⟩

#print axioms convex_prescription_exact_indices_mode
#print axioms convex_prescription_exact_indices
end
end KiwiLean.R001
