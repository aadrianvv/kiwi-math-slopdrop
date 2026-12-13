import KiwiLean.P5d.MeshExcursion

/-! The finite-dimensional hypothesis is deliberately visible. It is
not a path-space invariance principle. For centered iid increments of
finite variance, the first-crossing argument now supplies tightness. -/
namespace KiwiLean.P5d
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {d : ℕ} {P : ProbabilityMeasure Ω}
  {X : Ω → ℕ → VectorD d} {B : ProbabilityMeasure (WalkPath d)}

def dyadicLaw (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d) (j : ℕ) :=
  pathLaw P X (2^j)

def DyadicMeshCLT (P : ProbabilityMeasure Ω) (X : Ω → ℕ → VectorD d)
    (B : ProbabilityMeasure (WalkPath d)) : Prop :=
  ∀ k : ℕ, Tendsto (fun j ↦ meshLaw (2^k-1) (dyadicLaw P X j)) atTop
    (𝓝 (meshLaw (2^k-1) B))

private theorem enough_mesh (k : ℕ) : k ≤ 2^k-1 := by
  have : k < 2^k := Nat.lt_two_pow_self
  omega

theorem WalkIID.dyadic_tight (h : WalkIID X (P : Measure Ω)) (hc : DyadicMeshCLT P X B) :
    MeshTight (dyadicLaw P X) := by
  intro δ hδ ε hε
  let a := δ/6
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < ε/4 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((badMesh_vanishes B (half_pos ha)).eventually_lt_const he)
  obtain ⟨R,hR⟩ := exists_nat_gt (2 * traceVariance X (P : Measure Ω) / a^2)
  let k := max M R
  let m := 2^k-1
  have hm : k ≤ m := enough_mesh k
  have hk : m+1 = 2^k := Nat.sub_add_cancel (show 0 < (2:ℕ)^k by positivity)
  have hcut : 2 * traceVariance X (P : Measure Ω) ≤ ((m:ℝ)+1) * a^2 := by
    apply (div_le_iff₀ (by positivity : 0 < a^2)).mp
    have hu : (R:ℝ) ≤ m := Nat.cast_le.mpr ((le_max_right M R).trans hm)
    linarith only [hu,hR]
  have hs := endpointLarge_closed (d := d) m a
  have hb : (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real (endpointLarge m a) ≤ ε/4 := by
    rw [meshLaw_real _ _ hs.measurableSet]
    exact (measureReal_mono (endpointLarge_subset m ha)).trans
      (hM m ((le_max_left M R).trans hm)).le
  refine ⟨m,?_⟩
  have hh := eventual_closed_bound (hc k) hs he
  filter_upwards [eventually_ge_atTop k,hh] with j hj hlim
  have hn : (m+1)*2^(j-k) = 2^j := by rw [hk,← pow_add,Nat.add_sub_of_le hj]
  have ht := h.mesh_oscillation (L := 2^(j-k)) (by positivity) ha hcut
  rw [hn,show 6*a = δ by unfold a; ring] at ht
  change (meshLaw m (pathLaw P X (2^j)) : Measure (Fin (m+2) → VectorD d)).real
    (endpointLarge m a) ≤ (meshLaw m B : Measure (Fin (m+2) → VectorD d)).real
    (endpointLarge m a) + ε/4 at hlim
  exact ht.trans (by linarith only [hb,hlim])

theorem WalkIID.dyadic_weak (h : WalkIID X (P : Measure Ω))
    (hc : DyadicMeshCLT P X B) :
    Tendsto (dyadicLaw P X) atTop (𝓝 B) :=
  weak_of_mesh (fun M ↦ ⟨2^M-1,enough_mesh M,hc M⟩) (h.dyadic_tight hc)

theorem WalkIID.dyadic_second_upper (h : WalkIID X (P : Measure Ω))
    (hc : DyadicMeshCLT P X B) (N : ℕ) :
    limsup (fun j : ℕ ↦ ∫ ω, (count N (polygonal (2^j) (X ω)):ℝ)^2 ∂(P : Measure Ω))
      atTop ≤ cellSecond N B := by
  simpa only [dyadicLaw,pathLaw_second P h.measurable] using
    limsup_cellSecond N (h.dyadic_weak hc)

#print axioms WalkIID.dyadic_tight
#print axioms WalkIID.dyadic_weak
#print axioms WalkIID.dyadic_second_upper
end
end KiwiLean.P5d
