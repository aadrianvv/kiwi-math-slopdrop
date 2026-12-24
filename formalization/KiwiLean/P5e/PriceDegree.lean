import KiwiLean.P5e.PriceRange

/-! The positive homogeneous mean degree is intrinsic. If such a
function exists, neither an eigenvalue range nor a probabilistic
asymptotic must be postulated. Existence at the spherical eigenvalue
is a separate analytical question. -/
namespace KiwiLean.P5e.Cone.Mesh
open MeasureTheory Set Metric Filter KiwiLean.P5e.Squash Real RestartD
open scoped Topology
noncomputable section

private theorem power_le {S : ℝ → ℝ} {p q : ℝ}
    (hp : ExitPower p S) (hq : ExitPower q S) : p ≤ q := by
  by_contra! h
  obtain ⟨_,_,C,_,hb⟩ := hp
  obtain ⟨c,hc,_,_,hl⟩ := hq
  have ht := tendsto_rpow_atTop (by linarith : 0 < p/2-q/2)
  obtain ⟨t,ht,hu⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (ht.eventually (eventually_gt_atTop (C/c)))).exists
  have ht' := zero_lt_one.trans_le ht
  have he := mul_le_mul_of_nonneg_left (hl t ht).1
    (show 0 ≤ t^(p/2-q/2) by positivity)
  rw [← mul_assoc,← rpow_add ht',sub_add_cancel] at he
  exact ((div_lt_iff₀ hc).mp hu).not_ge (he.trans (hb t ht).2)

variable {d : ℕ} [Nonempty (Fin d)] {K : Set (Space d)}
    {v : Space d} {f g : Space d → ℝ} {p q : ℝ}

theorem HarmonicPrice.unique_degree (h : HarmonicPrice K v p f)
    (h' : HarmonicPrice K v q g) (hk : Pointed K) (hv : v ∈ K) : p = q := by
  obtain ⟨hp,hp'⟩ := h.range hk hv
  obtain ⟨hq,hq'⟩ := h'.range hk hv
  have h₁ := h.exit_power hk hp hp'
  have h₂ := h'.exit_power hk hq hq'
  exact le_antisymm (power_le h₁ h₂) (power_le h₂ h₁)

omit [Nonempty (Fin d)] in
theorem HarmonicPrice.corridor (h : HarmonicPrice K v p f) (hd : 2 ≤ d)
    (hk : Pointed K) (hv : v ∈ interior K) (C₀ : ℝ) (hC : 0 ≤ C₀) :
    0 < p ∧ p ≤ 1 ∧ ExitPower p (fun t ↦ (Law (standard d)).real (alive K v t)) ∧
      Nonempty (Corridor K v p C₀ (weightedLaw K v)) := by
  let : ∀ t, IsFiniteMeasure (weightedLaw K v t) := fun _ ↦ by
    unfold weightedLaw killed; infer_instance
  let : Nonempty (Fin d) := ⟨⟨0,by omega⟩⟩
  have hn : v ≠ 0 := by
    intro he
    have hu := h.normalized
    rw [he,neg_zero] at hu
    exact (h.positive _).mpr (by rw [hu]; norm_num) hk.zero
  obtain ⟨hp,hp'⟩ := h.range hk (interior_subset hv)
  have he := h.exit_power hk hp hp'
  refine ⟨hp,hp',he,?_⟩
  obtain ⟨D,hD⟩ := standard_bounds hk v
  refine hD.corridor hk (by simpa [Space] using hd) hv hn hp (by linarith) ?_ C₀ hC
  obtain ⟨c,hc,C,hC',hb⟩ := he
  refine ⟨c,hc,C,hC',fun t ht ↦ ?_⟩
  dsimp only [weightedLaw,alive]
  rw [(standardLaw v hk.closed).mass (zero_lt_one.trans_le ht)]
  exact hb t ht

#print axioms HarmonicPrice.unique_degree
#print axioms HarmonicPrice.corridor
end
end KiwiLean.P5e.Cone.Mesh
