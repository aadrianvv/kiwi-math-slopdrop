import KiwiLean.P5e.ConeMoment

/-! A stopped deterministic price register. A large attempted jump
freezes the register *before* that jump; no subsequent jump is accepted.
Every paid position is a value actually taken by the original path. -/
namespace KiwiLean.P5e.Cone.Mesh
open Set Filter Metric
open scoped Topology Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E]

def tick (N i : ℕ) := (i:ℝ)/N

def jump (x : ℝ → E) (N i : ℕ) := x (tick N (i+1)) - x (tick N i)

def live (δ t : ℝ) (x : ℝ → E) (N i : ℕ) : Prop :=
  tick N i < t ∧ ∀ j < i, ‖jump x N j‖ ≤ δ

def gain (f : E → ℝ) (δ : ℝ) (z y : E) :=
  if ‖y‖ ≤ δ then f (z+y) - f z else 0

def pay (f : E → ℝ) (δ t : ℝ) (x : ℝ → E) (N i : ℕ) :=
  f (x 0) + ∑ j ∈ Finset.range i,
    if live δ t x N j then gain f δ (x (tick N j)) (jump x N j) else 0

variable {N i : ℕ} (f : E → ℝ) (δ : ℝ) (x : ℝ → E) {t : ℝ}

theorem tick_step (N i : ℕ) : tick N (i+1) = tick N i + (N:ℝ)⁻¹ := by
  rw [tick,tick,Nat.cast_succ,add_div,one_div]

theorem tick_mem (hn : 0 < N) (hi : i ≤ N) : tick N i ∈ Icc (0:ℝ) 1 :=
  ⟨by unfold tick; positivity,(div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hi)⟩

theorem trace (ht : 0 ≤ t) (N i : ℕ) :
    ∃ j ≤ i, pay f δ t x N i = f (x (tick N j)) ∧ tick N j ≤ t + (N:ℝ)⁻¹ ∧
      (j = i ∨ t ≤ tick N j ∨ ∃ k < i, δ < ‖jump x N k‖) := by
  have hh : Monotone (tick N) := fun _ _ h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have he : 0 ≤ (N:ℝ)⁻¹ := by positivity
  induction i with
  | zero => exact ⟨0,le_rfl,by simp [pay,tick],by simpa [tick] using add_nonneg ht he,Or.inl rfl⟩
  | succ i ih =>
    obtain ⟨j,hj,hz,hu,hk⟩ := ih
    unfold pay at hz
    rw [pay,Finset.sum_range_succ,← add_assoc,hz]
    by_cases hw : live δ t x N i
    · have heq : j = i := hk.resolve_right <| by
        rintro (h|⟨k,hk,hk'⟩)
        · exact hw.1.not_ge (h.trans (hh hj))
        · exact hk'.not_ge (hw.2 k hk)
      subst j
      rw [ite_eq_left hw,gain]
      by_cases hl : ‖jump x N i‖ ≤ δ
      · refine ⟨i+1,le_rfl,?_,by rw [tick_step]; exact add_le_add hw.1.le le_rfl,Or.inl rfl⟩
        rw [ite_eq_left hl,jump,add_comm (x (tick N i)),sub_add_cancel,add_comm,sub_add_cancel]
      · exact ⟨i,by omega,by rw [ite_eq_right hl,add_zero],hu,
          Or.inr (Or.inr ⟨i,by omega,lt_of_not_ge hl⟩)⟩
    rw [ite_eq_right hw,add_zero]
    refine ⟨j,by omega,rfl,hu,Or.inr ?_⟩
    rcases hk with h|h|⟨k,hk,hk'⟩
    · subst j
      unfold live at hw
      push Not at hw
      by_cases hv : t ≤ tick N i
      · exact Or.inl hv
      obtain ⟨k,hk,hk'⟩ := hw (lt_of_not_ge hv)
      exact Or.inr ⟨k,by omega,hk'⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,by omega,hk'⟩

theorem pay_tendsto (hf : Continuous f) (hd : 0 < δ) (hx : Continuous x)
    (ht : t ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n : ℕ ↦ pay f δ t x (n+1) (n+1)) atTop (𝓝 (f (x t))) := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (0:ℝ) 1) hx.continuousOn
  obtain ⟨ε,he,hε⟩ := Metric.uniformContinuousOn_iff.mp hu δ hd
  refine Metric.tendsto_nhds.mpr (fun η hη ↦ ?_)
  obtain ⟨ρ,hr,hρ⟩ := Metric.continuousAt_iff.mp (show ContinuousAt (f ∘ x) t from (hf.comp hx).continuousAt) η hη
  have hn : Tendsto (fun n : ℕ ↦ (((n+1:ℕ):ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hn.eventually (gt_mem_nhds he),hn.eventually (gt_mem_nhds hr)] with n h₁ h₂
  let N := n+1
  have hp : 0 < N := by unfold N; omega
  have h₃ : (N:ℝ)⁻¹ < ε := h₁
  have h₄ : (N:ℝ)⁻¹ < ρ := h₂
  have h₅ : 0 ≤ (N:ℝ)⁻¹ := by positivity
  obtain ⟨j,hj,hz,hb,hk⟩ := trace f δ x ht.1 N N
  have hl : t ≤ tick N j := by
    rcases hk with h|h|⟨k,hk,hk'⟩
    · subst j
      rw [tick,div_self (by positivity : (N:ℝ) ≠ 0)]
      exact ht.2
    · exact h
    · have hs : dist (tick N (k+1)) (tick N k) < ε := by
        rwa [tick_step,Real.dist_eq,add_sub_cancel_left,abs_of_nonneg h₅]
      have hv := hε _ (tick_mem hp (Nat.succ_le_of_lt hk)) _ (tick_mem hp hk.le) hs
      rw [dist_eq_norm] at hv
      exact (hk'.not_ge hv.le).elim
  rw [hz]
  apply hρ
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hb,h₄]

#print axioms trace
#print axioms pay_tendsto
end
end KiwiLean.P5e.Cone.Mesh
