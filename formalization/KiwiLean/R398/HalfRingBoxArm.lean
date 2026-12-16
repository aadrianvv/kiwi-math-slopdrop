import KiwiLean.R398.PlacedCircuits

/-! Ordinary critical RSW gives a uniform small probability for
a monochromatic connection across a sufficiently wide square annulus.
This is the only probabilistic estimate needed for the bad escaped
anchor in CARDY §3; its deterministic thin-crosscut reduction has no
percolation input. -/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Classical Topology
noncomputable section

def BoxArm (c : Site) (a b : ℕ) : Set Config :=
  {ω | ∃ x ∈ boxAround c a, ∃ y ∉ boxAround c b, Walk (openSites ω) x y}

def BoxArmBlack (c : Site) (a b : ℕ) : Set Config :=
  flipColors ⁻¹' BoxArm c a b

theorem boxArm_measurable (c : Site) (a b : ℕ) : MeasurableSet (BoxArm c a b) := by
  let I := {p : Site×Site | p.1 ∈ boxAround c a ∧ p.2 ∉ boxAround c b}
  have eq : BoxArm c a b = ⋃ p : I, {ω : Config | Walk (openSites ω) p.val.1 p.val.2} := by
    ext ω
    simp only [BoxArm,mem_ofPred_eq,mem_iUnion]
    exact ⟨fun ⟨x,hx,y,hy,w⟩ => ⟨⟨(x,y),hx,hy⟩,w⟩,fun ⟨p,h⟩ => ⟨p.val.1,p.property.1,p.val.2,p.property.2,h⟩⟩
  rw [eq]
  apply MeasurableSet.iUnion
  intro p
  apply measurableSet_walk
  intro x
  exact (measurableSet_singleton true).preimage (measurable_pi_apply x)

private def annulusBand (c : Site) (t : ℕ) : Set Site :=
  {z | t/2 ≤ latticeDist c z} ∩ boxAround c t

private theorem centered_trial_local (c : Site) (t : ℕ) :
    SiteLocal (annulusBand c t) (centeredTrialSuccess c t) := by
  intro ω ν he
  have tr {ω' ν' : Config} (he' : ∀ z ∈ annulusBand c t, ω' z=ν' z) :
      ω' ∈ centeredTrialSuccess c t → ν' ∈ centeredTrialSuccess c t := by
    rintro ⟨C,h⟩
    exact ⟨C,fun x hx => (he' x ⟨C.boundary_lower hx,C.boundary_subset_box hx⟩).symm.trans (h hx)⟩
  exact ⟨tr he,tr (fun x hx => (he x hx).symm)⟩

private def blackRing (c : Site) (t : ℕ) : Set Config :=
  flipColors ⁻¹' centeredTrialSuccess c t

private theorem black_ring_local (c : Site) (t : ℕ) :
    SiteLocal (annulusBand c t) (blackRing c t) := by
  intro ω ν e
  exact centered_trial_local c t (fun z hz => congrArg not (e z hz))

private theorem black_ring_lower {p : ℝ}
    (h : ∀ c n, 20 ≤ n → p ≤ (siteLaw critical).real (centeredTrialSuccess c n))
    (c : Site) {t : ℕ} (ht : 20 ≤ t) : p ≤ (siteLaw critical).real (blackRing c t) := by
  have f : (annulusBand c t).Finite := (finite_boxAround c t).subset inter_subset_right
  have meas := (centered_trial_local c t).measurableSet f
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  exact (h c t ht).trans (mp.measureReal_preimage meas.nullMeasurableSet).symm.le

private def avoidLayers (c : Site) (a : ℕ) : ℕ → Set Config
  | 0 => univ
  | k+1 => avoidLayers c a k ∩ (blackRing c (4^(k+1)*a))ᶜ

private theorem boxes_mono (c : Site) {a b : ℕ} (h : a ≤ b) : boxAround c a ⊆ boxAround c b :=
  fun x hx => (show latticeDist c x ≤ a from hx).trans h

private theorem siteLocal_compl {S : Set Site} {T : Set Config} (h : SiteLocal S T) :
    SiteLocal S Tᶜ := by
  intro ω ν he
  exact not_congr (h he)

private theorem next_radius (a k : ℕ) : 4^(k+1)*a = 4*(4^k*a) := by rw [pow_succ]; ring

private theorem radius_mono (a k : ℕ) : 4^k*a ≤ 4^(k+1)*a := by rw [next_radius]; omega

private theorem avoidLayers_local (c : Site) (a n : ℕ) :
    SiteLocal (boxAround c (4^n*a)) (avoidLayers c a n) := by
  induction n with
  | zero => intro ω ν _; simp [avoidLayers]
  | succ k ih =>
    rw [avoidLayers]
    apply ((ih.mono (boxes_mono c (radius_mono a k))).inter
      ((siteLocal_compl (black_ring_local c (4^(k+1)*a))).mono inter_subset_right)).mono
    exact union_subset (by rfl) (by rfl)

private theorem layers_upper {p : ℝ} (pp : 0 ≤ 1-p)
    (h : ∀ c n, 20 ≤ n → p ≤ (siteLaw critical).real (centeredTrialSuccess c n))
    (c : Site) {a : ℕ} (ha : 20 ≤ a) (n : ℕ) :
    (siteLaw critical).real (avoidLayers c a n) ≤ (1-p)^n := by
  let μ := siteLaw critical
  induction n with
  | zero => simp [avoidLayers,measureReal_def]
  | succ k ih =>
    let t := 4^(k+1)*a
    let B := annulusBand c t
    have oldp : 0 < 4^k*a := by positivity
    have le : a ≤ 4^(k+1)*a := (Nat.le_mul_of_pos_left a (by positivity))
    have nt : 20 ≤ t := ha.trans le
    have fB : B.Finite := (finite_boxAround c t).subset inter_subset_right
    have disj : Disjoint (boxAround c (4^k*a)) B := Set.disjoint_left.mpr (by
      intro z hx hz
      have h₁ : latticeDist c z ≤ 4^k*a := hx
      have h₂ : (4^(k+1)*a)/2 ≤ latticeDist c z := hz.1
      rw [next_radius] at h₂
      omega)
    have mB : MeasurableSet (blackRing c t) := (black_ring_local c t).measurableSet fB
    have notB : μ.real (blackRing c t)ᶜ ≤ 1-p := by
      rw [probReal_compl_eq_one_sub mB]
      exact sub_le_sub_left (black_ring_lower h c nt) 1
    rw [avoidLayers,pow_succ]
    have eq : μ.real (avoidLayers c a k ∩ (blackRing c t)ᶜ) =
        μ.real (avoidLayers c a k)*μ.real (blackRing c t)ᶜ := by
      simp only [measureReal_def,← ENNReal.toReal_mul]
      exact congrArg ENNReal.toReal (local_independent (finite_boxAround _ _) fB disj
        (fun ω ν e => avoidLayers_local c a k (ω := ω) (ν := ν) e)
        (fun ω ν e => siteLocal_compl (black_ring_local c t) (ω := ω) (ν := ν) e))
    exact eq.le.trans (mul_le_mul ih notB measureReal_nonneg (pow_nonneg pp _))

private theorem boxArm_subset_avoidLayers (c : Site) {a b : ℕ} (ha : 20 ≤ a) (n : ℕ)
    (hb : 4^n*a ≤ b) : BoxArm c a b ⊆ avoidLayers c a n := by
  induction n with
  | zero => exact subset_univ _
  | succ k ih =>
    have old := ih ((radius_mono a k).trans hb)
    intro ω hω
    refine ⟨old hω,?_⟩
    rintro ⟨C,hC⟩
    obtain ⟨x,hx,y,hy,p⟩ := hω
    have hu : a ≤ 4^k*a := Nat.le_mul_of_pos_left _ (by positivity)
    have nt : 20 ≤ 4^(k+1)*a := ha.trans (hu.trans (radius_mono a k))
    have hsmall : a ≤ (4^(k+1)*a)/4 := by rw [next_radius]; omega
    have hI : x ∈ C.val.inside c := C.inner_box_inside nt (boxes_mono c hsmall hx)
    have hO : y ∉ C.val.inside c := fun h => hy (boxes_mono c hb (C.inside_subset_box h))
    obtain ⟨z,hz,w⟩ := LatticeCycle.meets_of_inside_out p hI hO
    have op : ω z = true := w.target_mem
    have cl : (!ω z) = true := hC hz
    rw [op] at cl
    exact Bool.false_ne_true cl

theorem critical_boxArm_small :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ c a b, 20 ≤ a → K*a ≤ b →
      (siteLaw critical).real (BoxArm c a b) ≤ ε := by
  intro ε pos
  obtain ⟨p,pp,h⟩ := critical_centered_annularSearch
  have p1 := (h 0 20 le_rfl).trans measureReal_le_one
  have hq : Tendsto (fun n : ℕ => (1-p)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  obtain ⟨n,hs⟩ := eventually_atTop.mp (hq.eventually (Iio_mem_nhds pos))
  refine ⟨4^n,Nat.one_le_pow n 4 (by decide),fun c a b ha hb => ?_⟩
  exact ((measureReal_mono (boxArm_subset_avoidLayers c ha n hb)).trans
    (layers_upper (by linarith) h c ha n)).trans (hs n le_rfl).le

theorem critical_boxArmBlack_small :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, 1 ≤ K ∧ ∀ c a b, 20 ≤ a → K*a ≤ b →
      (siteLaw critical).real (BoxArmBlack c a b) ≤ ε := by
  intro ε pos
  obtain ⟨K,hK,hs⟩ := critical_boxArm_small ε pos
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  refine ⟨K,hK,fun c a b ha hb => ?_⟩
  exact ((mp.measureReal_preimage (boxArm_measurable c a b).nullMeasurableSet).le).trans (hs c a b ha hb)

#print axioms critical_boxArm_small
#print axioms critical_boxArmBlack_small

end
end KiwiLean.R398.Arm

