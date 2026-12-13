import KiwiLean.P5e.SpectralMode

/-! A positive homogeneous mode minimizes degree among *all signed*
Dirichlet mean modes, by the nodal-domain comparison for survival.
This is not yet a construction of the mode. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric Filter KiwiLean.P5e.Squash Real RestartD
open scoped Topology ENNReal NNReal
noncomputable section

variable {d : ℕ} {K J : Set (Space d)} {f g : Space d → ℝ} {p q : ℝ} {v : Space d}

theorem survival_degree_mono (hk : IsClosed K) (hkj : K ⊆ J)
    (hp : ExitPower p (fun t ↦ (Law (standard d)).real (alive K v t)))
    (hq : ExitPower q (fun t ↦ (Law (standard d)).real (alive J v t))) : p ≤ q := by
  by_contra! h
  obtain ⟨_,_,C,_,hb⟩ := hp
  obtain ⟨c,hc,_,_,hl⟩ := hq
  have ht := tendsto_rpow_atTop (by linarith : 0 < p/2-q/2)
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (eventually_gt_atTop (C/c)))).exists
  have ht' := zero_lt_one.trans_le ht
  have hs : alive J v t ⊆ alive K v t := by
    intro x hx
    change ENNReal.ofReal t < hit (target (toEuclidean d) v K) x
    by_contra! hn
    obtain ⟨s,hs,hy⟩ := (hit_le_iff (target_closed _ _ hk) x t.toNNReal).mp hn
    exact hx.not_ge ((hit_le (F := target (toEuclidean d) v J) (x := x)
      (t := s) (hkj hy)).trans (ENNReal.coe_le_coe.mpr hs))
  have he := mul_le_mul_of_nonneg_left (hl t ht).1
    (show 0 ≤ t^(p/2-q/2) by positivity)
  rw [← mul_assoc,← rpow_add ht',sub_add_cancel] at he
  exact ((div_lt_iff₀ hc).mp hu).not_ge (he.trans
    ((mul_le_mul_of_nonneg_left (measureReal_mono hs) (by positivity)).trans (hb t ht).2))

theorem HarmonicPrice.other_start (h : HarmonicPrice K v p f)
    {x : Space d} (hx : x ∉ K) :
    ∃ F, HarmonicPrice K (-x) p F := by
  have hp := (h.positive _).mp hx
  have hf := h.mode.rescale (f x)⁻¹ (by positivity)
  refine ⟨_,hf.cont,fun z ↦ mul_nonneg (by positivity) (h.nonneg z),?_,?_,
    hf.homogeneous,hf.mean⟩
  · intro z
    rw [h.positive z]
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (f x)⁻¹)).symm
  · rw [neg_neg,inv_mul_cancel₀ hp.ne']

theorem HarmonicPrice.le_mode [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hk : Pointed K) (hv : v ∈ K) (hg : Mode K q g) : p ≤ q := by
  by_contra! hq
  obtain ⟨hp,hp'⟩ := h.range hk hv
  obtain ⟨x,hx⟩ := hg.nonzero
  obtain ⟨F,hF⟩ := h.other_start (x := x) (fun h' ↦ hx (hg.zero _ h'))
  have hm := hg.rescale (g x)⁻¹ (inv_ne_zero hx)
  have he := hm.nodal_price (v := -x) (by rw [neg_neg,inv_mul_cancel₀ hx])
  have hs := he.exit_power_closed hm.nodal_closed (hm.nodal_smul hk.zero)
    (hg.pos_degree hk.zero) (hq.le.trans hp')
  exact hq.not_ge (survival_degree_mono hk.closed hm.subset_nodal
    (hF.exit_power hk hp hp') hs)

/-- Angular eigenvalues in the ambient homogeneous mean-value formulation.
No eigenfunction positivity, minimality or geometric normalization required. -/
def meanSpectrum (K : Set (Space d)) : Set ℝ :=
  {lam | ∃ q : ℝ, ∃ g, Mode K q g ∧ lam = q*(q+(d:ℝ)-2)}

theorem HarmonicPrice.first [Nonempty (Fin d)] (h : HarmonicPrice K v p f)
    (hd : 2 ≤ d) (hk : Pointed K) (hv : v ∈ K) :
    IsLeast (meanSpectrum K) (p*(p+(d:ℝ)-2)) ∧
    spectralDegree d (p*(p+(d:ℝ)-2)) = p := by
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := (h.range hk hv).1
  refine ⟨⟨⟨p,f,h.mode,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨q,g,hg,rfl⟩
    have hu := h.le_mode hk hv hg
    exact mul_le_mul hu (by linarith) (by linarith) (hp.le.trans hu)
  · unfold spectralDegree
    rw [show p*(p+(d:ℝ)-2)+((d:ℝ)/2-1)^2 = (p+((d:ℝ)/2-1))^2 by ring,
      sqrt_sq (by linarith)]
    ring

#print axioms HarmonicPrice.le_mode
#print axioms HarmonicPrice.first
end
end KiwiLean.P5e.Cone.Mesh
