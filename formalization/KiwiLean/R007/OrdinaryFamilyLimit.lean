import KiwiLean.R007.OrdinaryCommonLimit

/-! Common-limit principle for two side parameters with a prescribed
asymptotic ratio. The family of thresholds is allowed to change with
the side, even after the accuracy and side have been fixed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter
open scoped Topology

abbrev OrdinaryPrice := ℕ → ℝ → (ℕ → ℝ) → ℝ

def OrdinaryFamilyLimit (Z : OrdinaryPrice) (θ c : ℝ) : Prop :=
  ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
    Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
    Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ k) →
      |Z (m n) (M n) b - c| ≤ ε

theorem ordinary_family_approximation (Z : OrdinaryPrice) (θ : ℝ)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ,
      ∀ {m : ℕ → ℕ} {M : ℕ → ℝ},
      Tendsto m atTop atTop → (∀ᶠ n in atTop, (m n : ℝ) ≤ M n) →
      Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ) →
      ∀ᶠ n in atTop, ∀ b : ℕ → ℝ, (∀ k ≤ m n, |b k| ≤ k) → |Z (m n) (M n) b - d| ≤ ε) :
    ∃ c : ℝ, OrdinaryFamilyLimit Z θ c := by
  let I := {x : (ℕ → ℕ) × (ℕ → ℝ) //
    Tendsto x.1 atTop atTop ∧ (∀ᶠ n in atTop, (x.1 n : ℝ) ≤ x.2 n) ∧
    Tendsto (fun n => (x.1 n : ℝ) / x.2 n) atTop (𝓝 θ)}
  let Y := fun (i : I) (n : ℕ) => Z (i.val.1 n) (i.val.2 n) (fun _ => 0)
  have zero (u : ℕ) : ∀ k ≤ u, |(0 : ℝ)| ≤ k := fun k _ => by simp
  have P : ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, ∀ i, ∀ᶠ n in atTop, |Y i n - d| ≤ ε := by
    intro ε ep
    obtain ⟨d,h⟩ := approx ε ep
    refine ⟨d,fun i => ?_⟩
    filter_upwards [h i.property.1 i.property.2.1 i.property.2.2] with n hn
    exact hn _ (zero _)
  obtain ⟨c,hc⟩ := common_approximation_limit Y P
  refine ⟨c,?_⟩
  intro m M ml cap heat ε ep
  let i : I := ⟨(m,M),ml,cap,heat⟩
  obtain ⟨d,h⟩ := approx (ε/2) (half_pos ep)
  have e : |c - d| ≤ ε/2 := by
    apply le_of_tendsto (((hc i).sub_const d).abs)
    filter_upwards [h ml cap heat] with n hn
    exact hn _ (zero _)
  filter_upwards [h ml cap heat] with n hn
  intro b bound
  exact (abs_sub_le _ d _).trans ((add_le_add (hn b bound)
    (by rwa [abs_sub_comm] : |d-c| ≤ ε/2)).trans_eq (add_halves ε))

theorem OrdinaryFamilyLimit.tendsto {Z : OrdinaryPrice} {θ c : ℝ} (h : OrdinaryFamilyLimit Z θ c)
    {m : ℕ → ℕ} {M : ℕ → ℝ} (ml : Tendsto m atTop atTop)
    (cap : ∀ᶠ n in atTop, (m n : ℝ) ≤ M n)
    (heat : Tendsto (fun n => (m n : ℝ) / M n) atTop (𝓝 θ))
    (b : ℕ → ℕ → ℝ) (bound : ∀ᶠ n in atTop, ∀ k ≤ m n, |b n k| ≤ k) :
    Tendsto (fun n => Z (m n) (M n) (b n)) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [h ml cap heat _ (half_pos ep),bound] with n est hb
  rw [Real.dist_eq]
  exact (est _ hb).trans_lt (half_lt_self ep)

#print axioms ordinary_family_approximation
#print axioms OrdinaryFamilyLimit.tendsto
end KiwiLean.R007.Gaussian
