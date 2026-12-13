import KiwiLean.P5e.WedgeChart
import KiwiLean.P5e.ConeRanked

/-! Explicit angular corollary. A whitened wedge of opening α is
specified by an isometric chart carrying the wedge to the sector
of opening α about the negative real axis. -/
namespace KiwiLean.P5e.Wedge
open Real InnerProductSpace KiwiLean.P5e.Squash KiwiLean.P5d RestartD
open KiwiLean.P5e.Cone.Mesh
noncomputable section

variable (a : Aperture) (e : Space 2 ≃ₗᵢ[ℝ] ℂ)
    {K : Set (Space 2)} {v : Space 2} {S : Matrix (Fin 2) (Fin 2) ℝ}

theorem wedge_price (hk : Pointed K) (hv : v ∈ interior K)
    (hw : K = e ⁻¹' a.sector) : ∃ f, HarmonicPrice K v a.degree f := by
  let g := a.potential ∘ e
  have hp (x : Space 2) : x ∉ K ↔ 0 < g x := by
    rw [hw]
    exact (a.potential_pos (e x)).symm
  have hn := KOrder.ne_zero_of_interior le_rfl hk hv
  have hb : 0 < g (-v) := (hp _).mp (fun h ↦ hn (hk.pointed _ (interior_subset hv) h))
  let C := (g (-v))⁻¹
  have hC : 0 < C := inv_pos.mpr hb
  have hc : Continuous (fun x ↦ C * g x) :=
    continuous_const.mul (a.potential_continuous.comp e.continuous)
  have hh : HarmonicOnNhd g Kᶜ := by
    intro x hx
    rw [hw] at hx
    exact harmonic_chart e (a.potential_harmonic (e x) hx)
  have hH : HarmonicOnNhd (C • g) Kᶜ := hh.const_smul
  refine ⟨fun x ↦ C * g x,hc,fun x ↦ mul_nonneg hC.le (le_max_left _ _),
    fun x ↦ (hp x).trans (mul_pos_iff_of_pos_left hC).symm,inv_mul_cancel₀ hb.ne',?_,
    sphereMean_of_harmonic hc hH⟩
  intro r hr x
  change C * a.potential (e (r • x)) = r^a.degree * (C * a.potential (e x))
  rw [map_smul,a.potential_smul hr,mul_left_comm]

theorem wedge_eigenvalue (hk : Pointed K) (hi : (interior K).Nonempty)
    (hw : K = e ⁻¹' a.sector) :
    firstDirichlet K = a.degree^2 ∧ Cone.spectralDegree 2 (firstDirichlet K) = a.degree := by
  obtain ⟨v,hv⟩ := hi
  obtain ⟨f,h⟩ := wedge_price a e hk hv hw
  obtain ⟨_,he,hp,_,_⟩ := h.classical_first le_rfl hk (interior_subset hv)
  refine ⟨he.trans ?_,hp⟩
  rw [Nat.cast_ofNat,add_sub_cancel_right,pow_two]

theorem wedge_interval (hs : S.PosDef) (hk : Pointed K) (hi : (interior K).Nonempty)
    (hw : KOrder.whiten S '' K = e ⁻¹' a.sector) :
    firstDirichlet (KOrder.whiten S '' K) = (π/(2*π-a.α))^2 ∧
    π/(2*(2*π-a.α)) < KOrder.exponent ((toEuclidean 2) ⁻¹' K) (wiener S) ∧
    KOrder.exponent ((toEuclidean 2) ⁻¹' K) (wiener S) < 1/2 := by
  obtain ⟨_,_,hl,hu⟩ := KOrder.ranked_interval le_rfl hs hk hi
  obtain ⟨v,hv⟩ := hi
  rw [← KOrder.whiteCone_image hs K] at hw hl ⊢
  obtain ⟨he,hp⟩ := wedge_eigenvalue a e (KOrder.white_pointed hs hk)
    ⟨_,KOrder.white_interior hs hv⟩ hw
  rw [hp] at hl
  refine ⟨he,?_,hu⟩
  rw [div_mul_eq_div_div_swap]
  exact hl

#print axioms wedge_price
#print axioms wedge_eigenvalue
#print axioms wedge_interval
end
end KiwiLean.P5e.Wedge
