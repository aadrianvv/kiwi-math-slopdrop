import KiwiLean.P5e.SpectralReadout

/-! Compact extraction lets all linear inequalities pass to the limit;
in particular, comparison of nested balls passes without first proving
regularity of the limiting harmonic function. -/
namespace KiwiLean.P5e.Cone.Caps
open MeasureTheory Metric Set Filter KiwiLean.P5e.Squash
open scoped ENNReal Topology Classical
noncomputable section

theorem hull_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {G : ι → V} {H : V} (h : H ∈ closedConvexHull ℝ (range G))
    (L J : V →L[ℝ] ℝ) (he : ∀ i, L (G i) ≤ J (G i)) : L H ≤ J H := by
  have hh : range G ⊆ {x | L x ≤ J x} := by rintro _ ⟨i,rfl⟩; exact he i
  refine closedConvexHull_min hh ?_ (isClosed_le L.continuous J.continuous) h
  intro x hx y hy a b ha hb _
  change L (a • x+b • y) ≤ J (a • x+b • y)
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left hx ha) (smul_le_smul_of_nonneg_left hy hb)

theorem hull_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ι : Type*} {G : ι → V} {H : V} (h : H ∈ closedConvexHull ℝ (range G))
    (L J : V →L[ℝ] ℝ) (he : ∀ i, L (G i) = J (G i)) : L H = J H :=
  le_antisymm (hull_le h L J fun i ↦ (he i).le) (hull_le h J L fun i ↦ (he i).ge)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {K : Set E} {ι : Type*}

structure Trace (K : Set E) (H : E → ℝ) : Prop where
  cont : ContinuousOn H (Disk E)
  meas : Measurable H
  nonneg : ∀ x, 0 ≤ H x
  zero : ∀ x ∈ K, H x = 0
  mean : ∀ z t, 0 < t → closedBall z t ⊆ Disk E → closedBall z t ⊆ Kᶜ →
    avg H z t = H z
  spread : ∀ z t, 0 < t → closedBall z t ⊆ Disk E → closedBall z t ⊆ Kᶜ →
    H z = 0 → ∀ y ∈ ball z (t/2), H y = 0

theorem hull_trace (hk : Pointed K) {F : ι → E → ℝ} (h : ∀ i, Profile K (F i))
    {G : ι → C(↥(Disk E),ℝ)} (he : ∀ i x, G i x = F i x.val)
    {H : C(↥(Disk E),ℝ)} (hu : H ∈ closedConvexHull ℝ (range G)) :
    Trace K (read H) := by
  let L := fun x : E ↦ (ContinuousMap.evalCLM ℝ (keep x) : C(↥(Disk E),ℝ) →L[ℝ] ℝ)
  have he' (i : ι) (x : E) (hx : x ∈ Disk E) : L x (G i) = F i x := by
    change read (G i) x = _
    rw [read_eq _ hx,he]
  have hn (x : E) : 0 ≤ read H x := by
    refine hull_le hu 0 (L x) (fun i ↦ ?_)
    change 0 ≤ G i (keep x)
    rw [he]
    exact (h i).nonneg _
  have hb : Disk E ⊆ closedBall (0:E) 2 := closedBall_subset_closedBall (by norm_num)
  refine ⟨read_cont H,read_meas H,hn,?_,?_,?_⟩
  · intro x hx
    refine hull_eq hu (L x) 0 (fun i ↦ ?_)
    change G i (keep x) = 0
    rw [he]
    apply (h i).zero
    change (if x ∈ Disk E then x else 0) ∈ K
    split
    · exact hx
    · exact hk.zero
  · intro z t ht ha hb'
    have hm : Measurable (fun u : Surface E ↦ z+t • u.val) := by fun_prop
    refine hull_eq hu (test (angle E) hm) (L z) (fun i ↦ ?_)
    rw [test_eq,he' i z (ha (mem_closedBall_self ht.le)),(h i).mean z t ht (ha.trans hb) hb']
    apply integral_congr_ae
    refine ae_of_all _ (fun u ↦ ?_)
    have hx : z+t • u.val ∈ Disk E := ha (by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,
        mem_sphere_zero_iff_norm.mp u.property,mul_one])
    exact he' i _ hx
  intro z t ht ha hb' hz y hy
  have hy' := mem_ball.mp hy
  have hy'' : y ∈ Disk E := ha (mem_closedBall.mpr (by linarith only [hy',ht]))
  let d := Module.finrank ℝ E
  have hc := hull_le hu ((t/2)^d • L y) (t^d • L z) (fun i ↦ by
    change (t/2)^d * L y (G i) ≤ t^d * L z (G i)
    rw [he' i _ hy'',he' i _ (ha (mem_closedBall_self ht.le))]
    exact (h i).compare (by positivity) ht (ha.trans hb) hb' (by linarith only [hy']))
  change (t/2)^d * read H y ≤ t^d * read H z at hc
  rw [hz,mul_zero] at hc
  exact le_antisymm (nonpos_of_mul_nonpos_right hc (by positivity)) (hn _)

#print axioms hull_trace
end
end KiwiLean.P5e.Cone.Caps
