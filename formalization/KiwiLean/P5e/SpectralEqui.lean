import KiwiLean.P5e.SpectralBoundary
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Compact

/-! Compactness of positive profiles normalized on a slightly larger ball.
Interior equicontinuity is just comparison of nested mean-value balls. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} {v z : E}

private theorem estimate {a b M D D' : ℝ} (hd : 0 < D) (hu : D ≤ D')
    (h₁ : D*a ≤ D'*b) (h₂ : D*b ≤ D'*a) (ha : a ≤ M) (hb : b ≤ M) :
    dist a b ≤ (D'-D)*M/D := by
  rw [Real.dist_eq,abs_le]
  constructor
  · rw [neg_le,le_div_iff₀ hd]
    linarith only [h₂,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)]
  rw [le_div_iff₀ hd]
  linarith only [h₁,mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hu)]

variable {ι : Type*} {F : ι → E → ℝ} {M : ℝ}

theorem equi_interior (hk : IsClosed K) (h : ∀ i, Profile K (F i))
    (hb : ∀ i, ∀ x ∈ closedBall (0:E) (3/2), F i x ≤ M)
    (hz : z ∉ K) (hz' : z ∈ closedBall (0:E) 1) : EquicontinuousAt F z := by
  have ha : z ∈ ball (0:E) (3/2) ∩ Kᶜ :=
    ⟨lt_of_le_of_lt (mem_closedBall.mp hz') (by norm_num),hz⟩
  obtain ⟨R,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_ball.inter hk.isOpen_compl).mem_nhds ha)
  have he : closedBall z R ⊆ closedBall (0:E) (3/2) :=
    hu.trans (inter_subset_left.trans ball_subset_closedBall)
  have hg := he.trans (closedBall_subset_closedBall (by norm_num : (3:ℝ)/2 ≤ 2))
  have hk' : closedBall z R ⊆ Kᶜ := hu.trans inter_subset_right
  let d := Module.finrank ℝ E
  let r := R/3
  have h₀ : 0 < r := by unfold r; positivity
  let g (x : E) := ((r+dist x z)^d-r^d)*M/r^d
  have hc : Continuous g := by unfold g; fun_prop
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  have hl : g z < ε := by simpa [g] using hε
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hl),ball_mem_nhds z h₀]
    with x hx hxr
  have hh := mem_ball.mp hxr
  let s := r+dist x z
  have hs : r ≤ s := le_add_of_nonneg_right dist_nonneg
  have hs' := h₀.trans_le hs
  have hR : s ≤ R := by unfold s; linarith only [hh,hr,show r = R/3 from rfl]
  have h₁ : closedBall z s ⊆ closedBall z R := closedBall_subset_closedBall hR
  have h₂ : closedBall x s ⊆ closedBall z R := by
    intro y hy
    refine (dist_triangle y x z).trans ?_
    have ht := mem_closedBall.mp hy
    unfold s at ht
    unfold r at ht hh
    linarith only [ht,hh]
  intro i
  have ht := (h i).compare (z := z) h₀ hs' (h₂.trans hg) (h₂.trans hk')
    (by unfold s; rw [dist_comm,add_comm])
  have ht' := (h i).compare (z := x) h₀ hs' (h₁.trans hg) (h₁.trans hk')
    (by unfold s; rw [add_comm])
  exact (estimate (pow_pos h₀ d) (pow_le_pow_left₀ h₀.le hs d) ht ht'
    (hb i z (ball_subset_closedBall ha.1)) (hb i x (he (h₂ (mem_closedBall_self hs'.le))))).trans_lt hx

theorem equi (hk : Pointed K) (hv : v ∈ interior K) (hn : v ≠ 0)
    (h : ∀ i, Profile K (F i))
    (hb : ∀ i, ∀ x ∈ closedBall (0:E) (3/2), F i x ≤ M)
    (hz : z ∈ closedBall (0:E) 1) : EquicontinuousAt F z := by
  by_cases hu : z ∈ K
  · exact equi_boundary hk hv hn h hb hu hz
  exact equi_interior hk.closed h hb hu hz

theorem Profile.cont {f : E → ℝ} (h : Profile K f) (hk : Pointed K) (hv : v ∈ interior K)
    (hn : v ≠ 0) : ContinuousOn f (closedBall (0:E) 1) := by
  obtain ⟨L,hL⟩ := h.bdd
  intro x hx
  have he := equi (F := fun _ : Unit ↦ f) (M := L) hk hv hn
    (fun _ ↦ h) (fun _ y _ ↦ hL y) hx
  exact (he.continuousAt ()).continuousWithinAt

theorem compact_range {X : Type*} [MetricSpace X] [CompactSpace X]
    (G : ι → C(X,ℝ)) (he : Equicontinuous (fun i ↦ ⇑(G i)))
    (hb : ∀ i x, G i x ∈ Icc (0:ℝ) M) : TotallyBounded (Set.range G) := by
  let T := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  let A := Set.range (T ∘ G)
  have ha (a : A) : ∃ i, T (G i) = a.val := a.property
  choose p hp using ha
  have hu : Equicontinuous ((↑) : A → X → ℝ) := by
    have hh : ((↑) : A → X → ℝ) = (fun i ↦ ⇑(G i)) ∘ p := by
      funext a
      change ⇑(a.val) = ⇑(T (G (p a)))
      rw [hp]
    rw [hh]
    exact he.comp p
  have hh := BoundedContinuousFunction.arzela_ascoli (Icc (0:ℝ) M) isCompact_Icc A
    (by rintro _ x ⟨i,rfl⟩; exact hb i x) hu
  refine (hh.image T.symm.continuous).totallyBounded.subset ?_
  rintro _ ⟨i,rfl⟩
  exact ⟨T (G i),subset_closure ⟨i,rfl⟩,T.symm_apply_apply _⟩

#print axioms equi
#print axioms compact_range
end
end KiwiLean.P5e.Cone.Caps
