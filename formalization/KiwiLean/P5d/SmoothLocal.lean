import KiwiLean.P5d.SmoothAverage

/-! The local Lindeberg price is only used on bounded measurable
functions of a single hidden packet, plus independent observation
noises. The two children can be replaced in succession. -/
namespace KiwiLean.P5d.Hybrid
open MeasureTheory Finset KiwiLean.P5d.Haar
noncomputable section

variable {m d j k : ℕ} {P G : ProbabilityMeasure (VectorD d)}
    {F : Coeff m d → ℝ} {M : ℝ}

def loss (k : ℕ) := ((k:ℝ)⁻¹)^5
def tail (k : ℕ) := ((2:ℝ)⁻¹)^(6*k)

theorem loss_nonneg (k : ℕ) : 0 ≤ loss k := by unfold loss; positivity
theorem tail_nonneg (k : ℕ) : 0 ≤ tail k := by unfold tail; positivity

def Feed (k : ℕ) (g : VectorD d → Coeff m d) : Prop :=
  ∃ a : Row m ℝ, (∃ J : Finset (Idx m), J.card ≤ k+2 ∧ ∀ i ∉ J, a i = 0) ∧
    (∀ i, |a i| ≤ 1) ∧ ∀ x i, g x i = g 0 i + a i • x

private theorem node_eq (h : Test ((2:ℝ)^k) F)
    (P G : ProbabilityMeasure (VectorD d)) (j : ℕ)
    (g : VectorD d → Coeff m d) (hg : Measurable g)
    (a : Row m ℝ) (ha : ∀ x i, g x i = g 0 i + a i • x) :
    avg (nodeLaw P j) (blur G k F ∘ g) =
      Smooth.localTrial P G k (2^j) a (fun z ↦ F (g 0 + z)) := by
  let s (v : Coeff j d) := ∑ i, v i
  have hs : Measurable s := Finset.measurable_fun_sum _ (fun i _ ↦ measurable_pi_apply i)
  have he : MeasurePreserving s (rowLaw P j : Measure (Coeff j d))
      (nodeLaw P j : Measure (VectorD d)) := ⟨hs,rfl⟩
  rw [((h.blur G k).comp hg).avg_map he]
  change (∫ v, ∫ z, F (g (s v) + (k:ℝ)^20 • z) ∂(iid m (G : Measure (VectorD d)))
    ∂(iid j (P : Measure (VectorD d)))) = _
  unfold Smooth.localTrial
  apply integral_congr_ae
  filter_upwards with v
  apply integral_congr_ae
  filter_upwards with z
  apply congrArg F
  funext i
  rw [Pi.add_apply,ha,Pi.smul_apply,add_assoc]
  rfl

theorem node_near (hc : Smooth.LocalPrice P G k) (hj : j ≤ k)
    (h : Test ((2:ℝ)^k) F) {g : VectorD d → Coeff m d}
    (hg : Measurable g) (ht : Feed k g) :
    Near (1+loss k) (tail k) (avg (nodeLaw P j) (blur G k F ∘ g))
      (avg (nodeLaw G j) (blur G k F ∘ g)) := by
  obtain ⟨a,hs,ha,he⟩ := ht
  rw [node_eq h P G j g hg a he,node_eq h G G j g hg a he]
  have hu : Test ((2:ℝ)^k) (fun z ↦ F (g 0 + z)) :=
    h.comp (measurable_const.add measurable_id)
  obtain ⟨h₁,h₂⟩ := hc a hs ha (2^j) (Nat.pow_le_pow_right (by decide) hj)
    _ hu.meas hu.nonneg hu.bound
  have hh (x : ℝ) : (1+loss k)*x + tail k ≤ (1+loss k)*(x + tail k) := by
    rw [mul_add]
    exact add_le_add le_rfl (le_mul_of_one_le_left (tail_nonneg _)
      (le_add_of_nonneg_right (loss_nonneg _)))
  exact ⟨h₁.trans (hh _),h₂.trans (hh _)⟩

structure Node (k : ℕ) (g : VPair d → Coeff m d) : Prop where
  meas : Measurable g
  left : ∀ y, Feed k (fun x ↦ g (both (x,y)))
  right : ∀ x, Feed k (fun y ↦ g (both (x,y)))
  sum : ∀ y, Feed k (fun x ↦ g (x,y))

private theorem coupled_near (hc : Smooth.LocalPrice P G k) (hj : j ≤ k)
    (h : Test ((2:ℝ)^k) F) {g : VPair d → Coeff m d} (hg : Node k g) :
    Near ((1+loss k)*(1+loss k)) (tail k + tail k)
      (avg (coupled P j) (blur G k F ∘ g)) (avg (coupled G j) (blur G k F ∘ g)) := by
  let H := blur G k F ∘ g ∘ both
  have hH : Test ((2:ℝ)^k) H := (h.blur G k).comp (hg.meas.comp (both_measurable d))
  have he (Q : ProbabilityMeasure (VectorD d)) :
      avg (coupled Q j) (blur G k F ∘ g) = avg (tensor (nodeLaw Q j) (nodeLaw Q j)) H :=
    ((h.blur G k).comp hg.meas).avg_map ⟨both_measurable d,rfl⟩
  rw [he P,he G]
  have hl : Near (1+loss k) (tail k)
      (avg (tensor (nodeLaw P j) (nodeLaw P j)) H)
      (avg (tensor (nodeLaw G j) (nodeLaw P j)) H) := by
    rw [hH.tensor_symm,hH.tensor_symm]
    apply avg_near _ (hH.left _) (hH.left _)
    intro y
    exact node_near hc hj h
      (hg.meas.comp ((both_measurable d).comp (measurable_id.prodMk measurable_const)))
      (hg.left y)
  have hr : Near (1+loss k) (tail k)
      (avg (tensor (nodeLaw G j) (nodeLaw P j)) H)
      (avg (tensor (nodeLaw G j) (nodeLaw G j)) H) := by
    rw [hH.tensor_eq,hH.tensor_eq]
    apply avg_near _ (hH.right _) (hH.right _)
    intro x
    exact node_near hc hj h
      (hg.meas.comp ((both_measurable d).comp (measurable_const.prodMk measurable_id)))
      (hg.right x)
  exact hl.trans hr (le_add_of_nonneg_right (loss_nonneg _))
    (le_add_of_nonneg_right (loss_nonneg _)) (tail_nonneg _) (tail_nonneg _)

theorem pair_near (hc : Smooth.LocalPrice P G k) (hj : j+1 ≤ k)
    (hG : CenteredLaw (G : Measure (VectorD d))) (h : Test ((2:ℝ)^k) F)
    {g : VPair d → Coeff m d} (hg : Node k g) :
    Near ((1+loss k)^3) (3*tail k)
      (avg (coupled P j) (blur G k F ∘ g)) (avg (fresh P G j) (blur G k F ∘ g)) := by
  have h₁ := coupled_near hc (show j ≤ k by omega) h hg
  rw [(gaussian_nodes hG j).2] at h₁
  have h₂ : Near (1+loss k) (tail k)
      (avg (fresh P G j) (blur G k F ∘ g)) (avg (fresh G G j) (blur G k F ∘ g)) := by
    have hh := (h.blur G k).comp hg.meas
    unfold fresh
    rw [hh.tensor_symm,hh.tensor_symm]
    apply avg_near _ (hh.left _) (hh.left _)
    intro y
    exact node_near hc hj h (hg.meas.comp (measurable_id.prodMk measurable_const)) (hg.sum y)
  have hl : 1 ≤ 1 + loss k := le_add_of_nonneg_right (loss_nonneg k)
  rw [pow_succ,sq,show 3*tail k = tail k + tail k + tail k by ring]
  exact h₁.trans h₂.symm (one_le_mul_of_one_le_of_one_le hl hl) hl
    (add_nonneg (tail_nonneg _) (tail_nonneg _)) (tail_nonneg _)

#print axioms node_near
#print axioms pair_near
end
end KiwiLean.P5d.Hybrid
