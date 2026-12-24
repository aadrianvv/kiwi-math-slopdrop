import KiwiLean.P5e.ConeCompress

/-! The two probabilistic bad-parent tests transport through compression.
No Gaussian invariance under the compression itself is assumed. -/
namespace KiwiLean.P5e.Squash
open MeasureTheory ProbabilityTheory Visits Finset Filter Real
noncomputable section

theorem cover_family (m R : ℕ) (C : Finset Plane) (X : ℝ → Plane) :
    ∃ D : Finset Plane, D.card ≤ C.card * 2^m ∧
      C.biUnion (fun q ↦ occupied R q (shrink m ∘ X)) ⊆
        D.biUnion (fun q ↦ occupied R q X) := by
  classical
  choose S hs ht using fun p ↦ cover_occupied m R p X
  refine ⟨C.biUnion S,card_biUnion_le.trans ((sum_le_sum
    (fun p _ ↦ hs p)).trans_eq (by simp)),?_⟩
  intro i hi
  obtain ⟨p,hp,he⟩ := mem_biUnion.mp hi
  obtain ⟨q,hq,hw⟩ := mem_biUnion.mp (ht p he)
  exact mem_biUnion.mpr ⟨q,mem_biUnion.mpr ⟨p,hp,hq⟩,hw⟩

theorem count_transfer (m R : ℕ) (p : Plane) (X : ℝ → Plane)
    {K : ℝ} (hk : 0 ≤ K) (hu : ∀ q, ((occupied R q X).card:ℝ) ≤ K) :
    ((occupied R p (shrink m ∘ X)).card:ℝ) ≤ (2:ℝ)^m * K := by
  classical
  obtain ⟨C,hC,hc⟩ := cover_occupied m R p X
  have he := (card_le_card hc).trans card_biUnion_le
  refine (Nat.cast_le.mpr he).trans ?_
  rw [Nat.cast_sum]
  refine (sum_le_sum (fun q _ ↦ hu q)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) hk

def expand (m : ℕ) (p : Plane) : Plane := (p.1,p.2*(2:ℝ)^m)

theorem segment_transfer (m : ℕ) {X : ℝ → Plane} {w ε : ℝ} (he : 0 < ε)
    (ht : segmentTest w (ε/(2:ℝ)^m) (shrink m ∘ X)) : segmentTest w ε X := by
  obtain ⟨p,d,hd,l,u,t,h₀,h₁,hg,hw⟩ := ht
  have hε : ε/(2:ℝ)^m ≤ ε := div_le_self he.le (one_le_pow₀ (by norm_num))
  refine ⟨expand m p,expand m d,hd,l,u,t,h₀,h₁,fun i hi ↦
    ⟨(hg i hi).1,(hg i hi).2.1.trans hε,(hg i hi).2.2⟩,?_⟩
  intro i hi
  obtain ⟨hl,hu,hx,hy⟩ := hw i hi
  simp only [Function.comp_apply,shrink_apply] at hx hy
  refine ⟨hl,hu,hx.trans hε,?_⟩
  simp only [expand]
  rw [show (X (t i)).2 - (p.2 * (2:ℝ)^m + u i * (d.2 * (2:ℝ)^m)) =
    ((X (t i)).2/(2:ℝ)^m - (p.2 + u i*d.2)) * (2:ℝ)^m by field_simp,
    abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
  exact (le_div_iff₀ (by positivity)).mp hy

theorem parent_small (m : ℕ) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ) :
    ∀ᶠ R : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ μ.real {ω | badParent R ε (shrink m ∘ X ω)} ≤
      (1/(4*((R^2:ℕ):ℝ)))^20 := by
  have hc : 0 ≤ coefficient 41 := by
    have := drop_pos
    unfold coefficient
    positivity
  filter_upwards [half_budget,polylog_small ((2:ℝ)^m * coefficient 41) (by positivity),
    eventually_gt_atTop 0] with R hR hu hp
  let p := (1/(4*((R^2:ℕ):ℝ)))^20
  obtain ⟨ε,hε,he⟩ := H.segment_small (show 0 < 1/(2*(R:ℝ)) by positivity)
    (show 0 < p/2 by unfold p; positivity)
  refine ⟨ε/(2:ℝ)^m,by positivity,?_⟩
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) ((measureReal_union_le _ _).trans
    ((add_le_add ((square_visits H (show 1 ≤ 41 by decide) hp).trans hR)
      (he ε le_rfl).le).trans_eq (add_halves p)))
  intro ω hω
  rcases hω with ⟨z,hz⟩ | hw
  · left
    by_contra h
    rw [mul_assoc] at hu
    apply hz.not_ge
    refine (count_transfer m R z (X ω) (by positivity) ?_).trans hu
    exact fun q ↦ le_of_not_gt fun hq ↦ h ⟨q,hq⟩
  · exact Or.inr (segment_transfer m hε hw)

#print axioms parent_small
end
end KiwiLean.P5e.Squash