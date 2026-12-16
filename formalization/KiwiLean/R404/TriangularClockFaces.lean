import KiwiLean.R404.TriangularClockDisk

/-!
# The relative error from a four-face coupling

The supplier gives finite records of the two outer explorations.
On matching records their continuation probabilities agree. On
the exceptional records both continuations must still pay for an
inner arm, uniformly comparable to the conditional target. A small
failure probability alone would give only an absolute error.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

/-- A coupling of conditional continuation probabilities with finite
records. The exceptional set need not leave the same interior. -/
def FaceCoupling (x y η K : ℝ) : Prop :=
  ∃ (n : ℕ) (μ a b : Fin n → ℝ) (bad : Finset (Fin n)),
    (∀ i, 0 ≤ μ i) ∧ (∑ i, μ i) = 1 ∧
    (∀ i, a i ∈ Icc (0:ℝ) 1 ∧ b i ∈ Icc (0:ℝ) 1) ∧
    (∑ i, μ i*a i) = x ∧ (∑ i, μ i*b i) = y ∧
    (∀ i, i ∉ bad → a i = b i) ∧
    (∑ i ∈ bad, μ i) ≤ η ∧
    ∀ i ∈ bad, a i ≤ K*x ∧ b i ≤ K*x

theorem FaceCoupling.relative {x y η K : ℝ} (h : FaceCoupling x y η K)
    (hx : 0 ≤ x) (hk : 0 ≤ K) : |x-y| ≤ η*(K*x) := by
  obtain ⟨n,μ,a,b,bad,hn,_,range,av,bv,same,small,cap⟩ := h
  have eq : x-y = ∑ i ∈ bad, μ i*(a i-b i) := by
    calc
      _ = ∑ i, μ i*(a i-b i) := by simp_rw [mul_sub,Finset.sum_sub_distrib,av,bv]
      _ = _ := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by rw [same i hi,sub_self,mul_zero])
  rw [eq]
  calc
    _ ≤ ∑ i ∈ bad, |μ i*(a i-b i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ bad, μ i*(K*x) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      rw [abs_mul,abs_of_nonneg (hn i)]
      apply mul_le_mul_of_nonneg_left _ (hn i)
      obtain ⟨aa,bb⟩ := cap i hi
      obtain ⟨⟨a0,_⟩,⟨b0,_⟩⟩ := range i
      exact abs_le.mpr ⟨by linarith only [bb,a0],by linarith only [aa,b0]⟩
    _ = (∑ i ∈ bad, μ i)*(K*x) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right small (mul_nonneg hk hx)

theorem FaceCoupling.scaled {S D A B t η K : ℝ} (h : FaceCoupling (S/A) (D/B) η K)
    (hs : 0 ≤ S) (ha : 0 < A) (ht : 0 ≤ t) (hk : 0 ≤ K) :
    |S*t - A/B*(D*t)| ≤ η*(K*(S*t)) := by
  have main := h.relative (div_nonneg hs ha.le) hk
  have hp := mul_nonneg ha.le ht
  have eq : S*t - A/B*(D*t) = (S/A - D/B)*(A*t) := by
    rw [sub_mul,← mul_assoc (S/A) A t,div_mul_cancel₀ _ ha.ne']
    ring
  rw [eq,abs_mul,abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_right main hp).trans_eq (by field_simp)

/-- Inner square of radius bR; Q and D are any specified outer tests
for the square and disk respectively. Their arm-order and boundary
conventions must realize the two inclusions for the source arms. -/
abbrev OuterTest := ℝ → ℝ → Set Config

def chance (E : Set Config) := (siteLaw critical).real E

structure ShapeInput (Q D : OuterTest) (A K κ : ℝ) : Prop where
  scale : 0 < A
  cost : 0 < K
  power : 0 < κ
  cover : ∀ b ∈ Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
    alternating (exterior R) ⊆ Q b R ∧ alternating (diskExit R) ⊆ D b R
  fixed : ∀ b ∈ Ioo (0:ℝ) (1/4), ∃ L : ℝ,
    Tendsto (fun R : ℝ => chance (Q b R) / chance (D b R)) atTop (𝓝 L)
  coupled : ∀ b ∈ Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop,
    FaceCoupling (weight (exterior R) / chance (Q b R))
      (weight (diskExit R) / chance (D b R)) (A*b^κ) K

theorem ShapeInput.compare {Q D : OuterTest} {A K κ : ℝ} (h : ShapeInput Q D A K κ)
    {T : ℝ → Set Site} {C d : ℝ} (disk : DiskInput T C d)
    {b : ℝ} (hb : b ∈ Ioo (0:ℝ) (1/4)) :
    ∀ᶠ R : ℝ in atTop, |weight (exterior R)*R^(5/4:ℝ) -
        chance (Q b R)/chance (D b R)*(weight (diskExit R)*R^(5/4:ℝ))| ≤
      A*K*(d+1)*b^κ := by
  filter_upwards [h.cover b hb,h.coupled b hb,disk.control,eventually_gt_atTop (0:ℝ)]
    with R inc pair ctrl rp
  have rp' := Real.rpow_nonneg rp.le (5/4:ℝ)
  have pd := disk.positive
  have pos : 0 < weight (exterior R) :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ctrl.2.1) rp'
  have qa : 0 < chance (Q b R) := pos.trans_le (measureReal_mono inc.1)
  have main := pair.scaled (weight_nonneg _) qa rp' h.cost.le
  have ka := h.scale
  have kb := h.cost
  have bp := hb.1
  refine main.trans ?_
  calc
    _ ≤ A*b^κ*(K*(d+1)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ctrl.2.2 kb.le) (by positivity)
    _ = _ := by ring

end
end KiwiLean.R404.Triangular.Clock
