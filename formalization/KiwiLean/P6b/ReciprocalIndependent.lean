import KiwiLean.P6b.ReciprocalRecordCore
import KiwiLean.P6b.IndependentUpper

/-! The factorial bound at a reciprocal density. Uniform limiting masses
give exactly the fixed prefactor, and independence allows the comparison
entropy on the entire admissible interval. -/
namespace KiwiLean.P6b.Reciprocal
open KiwiLean.P6a KiwiLean.P6b.Deletion Finset Filter
open scoped Topology
noncomputable section

variable {I : Type} [Fintype I] {t : ℕ} {H : ℝ → ℝ}

theorem massConstant_uniform (t : ℕ) (hI : Fintype.card I = t+1) :
    massConstant t (fun _ : I ↦ pivot t) = scale t := by
  unfold massConstant scale
  rw [prod_const,card_univ,hI]
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul_natCast (pivot_pos t).le,← Real.rpow_natCast_mul (pivot_pos t).le]
  ring_nf

theorem factor_le_model {W : Type} [Fintype W] (c : W → I)
    (hI : Fintype.card I = t+1) (h : Scalar.Profile H) {q b : ℝ}
    (hq : q ∈ Set.Ioc (0:ℝ) 1) (hb : 0 ≤ b) (hgap : 0 ≤ colorEntropyGap c H q)
    (hmc : massConstant t (partMass c) ≤ b * scale t) :
    massPrefactor (fun i ↦ (colorPart c i).card) (Fintype.card W) ≤
      b * modelB t H (Fintype.card W) q := by
  let n := (Fintype.card W : ℝ)
  let A := n^((t : ℝ)/2)
  let S := ∑ i, partMass c i * Real.log (partMass c i)
  have hA : 0 ≤ A := by unfold A n; positivity
  have he : -n*(-S) ≤ -n*tangent t H q := by
    change 0 ≤ n*(-S-H q) at hgap
    have hh := mul_le_mul_of_nonneg_left (tangent_le_profile h t hq)
      (show 0 ≤ n from Nat.cast_nonneg _)
    linarith only [hgap,hh]
  rw [massPrefactor_factor t hI]
  change massConstant t (partMass c) * A * Real.exp (-n*(-S)) ≤
    b * (scale t * A * Real.exp (-n*tangent t H q))
  rw [← mul_assoc b,← mul_assoc b]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hmc hA) (Real.exp_le_exp.mpr he)
    (Real.exp_pos _).le (mul_nonneg (mul_nonneg hb (scale_pos t).le) hA)

theorem graphModel_upper_of_independent [LinearOrder I] [Nonempty I]
    {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] [∀ j, Nonempty (V j)]
    (h : Scalar.Profile H) (ht : 1 ≤ t) (hI : Fintype.card I = t+1)
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (c : ∀ j, V j → I) (Δ : ℕ → ℕ)
    (hn : Tendsto (fun j ↦ (Fintype.card (V j) : ℝ)) atTop atTop)
    (hx : Tendsto (fun j ↦ density (G j)) atTop (𝓝 (pivot t)))
    (hm : ∀ i, Tendsto (fun j ↦ partMass (c j) i) atTop (𝓝 (pivot t)))
    (hΔ : Tendsto (fun j ↦ (Δ j : ℝ)/Fintype.card (V j)) atTop (𝓝 0))
    (hc : ∀ᶠ j in atTop, ∀ x, (crossMiss (G j) (c j) x).card ≤ Δ j)
    (hind : ∀ᶠ j in atTop, ∀ x y, (G j).Adj x y → c j x ≠ c j y) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop, gridVolume (G j)/graphModel t H (G j) ≤ b := by
  have hmass := tendsto_massConstant t (fun j ↦ partMass (c j)) (fun _ ↦ pivot t) hm
  rw [massConstant_uniform t hI] at hmass
  intro b hb
  obtain ⟨a,ha,hab⟩ := exists_between hb
  have ha' := zero_lt_one.trans ha
  let r := b/a
  have hr : 1 < r := (one_lt_div ha').mpr hab
  have hr' : scale t < r * scale t := lt_mul_of_one_lt_left (scale_pos t) hr
  have hg := chamber_mass_upper G c (fun _ ↦ pivot t) Δ (fun _ ↦ pivot_pos t) hn hm hΔ hc a ha
  filter_upwards [hg,hmass.eventually_lt_const hr',hind,
    hx.eventually_const_lt (pivot_pos t), hx.eventually_lt_const (pivot_lt_one ht)]
    with j hj hk hi hjl hju
  have he := colorEntropyGap_nonneg (G j) h (c j) hi le_rfl hju.le
  have hf := factor_le_model (c j) hI h ⟨hjl,hju.le⟩ (zero_lt_one.trans hr).le he hk.le
  apply (div_le_iff₀ (graphModel_pos t H (G j))).mpr
  calc
    gridVolume (G j) ≤ a * (r * graphModel t H (G j)) :=
      hj.trans (mul_le_mul_of_nonneg_left hf ha'.le)
    _ = b * graphModel t H (G j) := by
      rw [← mul_assoc,show a * r = b from mul_div_cancel₀ _ ha'.ne']

theorem record_upper {ρ : ℝ} (h : Scalar.Profile H) (ht : 1 ≤ t)
    (g : ℕ → GraphPoint) (large : ∀ j, 2 < (g j).n)
    (ε : ℕ → ℝ) (he : Tendsto ε atTop (𝓝 0))
    (hr : ∀ j, DeletionBound GraphPoint.n GraphPoint.p (score t H) (g j) 4 (ε j))
    (hn : Tendsto (fun j ↦ (g j).n) atTop atTop)
    (hp : Tendsto (fun j ↦ (g j).p) atTop (𝓝 (pivot t)))
    (hscore : ∀ᶠ j in atTop, ρ ≤ score t H (g j)) :
    ∀ b : ℝ, 1 < b → ∀ᶠ j in atTop, (g j).vol / graphModel t H (g j).graph ≤ b := by
  obtain ⟨c,Δ,L,hΔ,hc,hind⟩ := graph_record_core h ht (Fintype.card_fin (t+1))
    g large ε he hr hn hp hscore
  have hnR : Tendsto (fun j ↦ ((g j).n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  exact graphModel_upper_of_independent (V := fun j ↦ (g j).V)
    h ht (Fintype.card_fin (t+1)) (fun j ↦ (g j).graph) c Δ hnR hp L.1 hΔ hc hind

#print axioms massConstant_uniform
#print axioms graphModel_upper_of_independent
#print axioms record_upper
end
end KiwiLean.P6b.Reciprocal
