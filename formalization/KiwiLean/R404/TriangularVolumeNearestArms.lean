import KiwiLean.R404.TriangularVolumeTupleExpansion
import KiwiLean.R404.TriangularArmTranslation

/-! R404 VOLUME §1, (4) in exact lattice form: each member of an
anchored connected tuple pays its nearest-neighbor arm cost. Only
positive radii are tested, so repetitions, including zeros, are
handled without falsely claiming independence of overlapping boxes. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Function Finset
open scoped ENNReal Classical Real ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem exists_offDiagonal_latticeDist {ι : Type*} [Nontrivial ι] (x : ι → Site) (i : ι) :
    ∃ n : ℕ, ∃ j ≠ i, latticeDist (x i) (x j) = n := by
  obtain ⟨j,hj⟩ := exists_ne i
  exact ⟨_,j,hj,rfl⟩

def nearestLatticeDist {ι : Type*} [Nontrivial ι] (x : ι → Site) (i : ι) : ℕ :=
  Nat.find (exists_offDiagonal_latticeDist x i)

theorem nearestLatticeDist_le {ι : Type*} [Nontrivial ι] (x : ι → Site) {i j : ι} (h : i ≠ j) :
    nearestLatticeDist x i ≤ latticeDist (x i) (x j) :=
  Nat.find_min' (exists_offDiagonal_latticeDist x i) ⟨j,h.symm,rfl⟩

theorem exists_nearestLatticeDist {ι : Type*} [Nontrivial ι] (x : ι → Site) (i : ι) :
    ∃ j ≠ i, latticeDist (x i) (x j) = nearestLatticeDist x i :=
  Nat.find_spec (exists_offDiagonal_latticeDist x i)

def nearestArmRadius {ι : Type*} [Nontrivial ι] (x : ι → Site) (i : ι) : ℕ :=
  nearestLatticeDist x i / 4

theorem nearestArmRadius_le_of_box {ι : Type*} [Nontrivial ι] {R : ℕ}
    (x : ι → Site) (hx : ∀ i, x i ∈ boxAround 0 R) (i : ι) :
    nearestArmRadius x i ≤ R := by
  obtain ⟨j,_,hj⟩ := exists_nearestLatticeDist x i
  have ha : latticeDist (x i) 0 ≤ R := by rw [latticeDist_comm]; exact hx i
  have hb : latticeDist 0 (x j) ≤ R := hx j
  have h := latticeDist_triangle (x i) 0 (x j)
  rw [hj] at h
  unfold nearestArmRadius
  omega

theorem nearestArmBoxes_disjoint {ι : Type*} [Nontrivial ι] (x : ι → Site) {i j : ι} (hn : i ≠ j)
    (hi : 0 < nearestArmRadius x i) :
    Disjoint (boxAround (x i) (nearestArmRadius x i)) (boxAround (x j) (nearestArmRadius x j)) := by
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have ha : latticeDist (x i) z ≤ nearestArmRadius x i := hz
  have hb : latticeDist z (x j) ≤ nearestArmRadius x j := by rw [latticeDist_comm]; exact hz'
  have hm := latticeDist_triangle (x i) z (x j)
  have hc := nearestLatticeDist_le x hn
  have hd := nearestLatticeDist_le x hn.symm
  rw [latticeDist_comm (x j) (x i)] at hd
  unfold nearestArmRadius at *
  omega

theorem jointOrigin_subset_nearestArm {ι : Type*} [Nontrivial ι] (x : ι → Site) (i : ι) :
    jointOrigin x ⊆ fullPlaneArm (x i) (nearestArmRadius x i) := by
  intro ω h
  obtain ⟨j,_,hj⟩ := exists_nearestLatticeDist x i
  have hL : nearestArmRadius x i ≤ latticeDist (x i) (x j) := hj.symm ▸ Nat.div_le_self _ 4
  exact ⟨x j,hL,(mem_originCluster_iff_walk.mp (h i)).symm.trans (mem_originCluster_iff_walk.mp (h j))⟩

/-- An arbitrary finite family of disjoint local arm boxes has exact
joint product probability under the actual independent site law. -/
theorem fullPlaneArms_iInter_eq_prod {ι : Type*} [Fintype ι] (p : Set.Icc (0 : ℝ) 1)
    (x : ι → Site) (L : ι → ℕ)
    (hD : Pairwise (fun i j => Disjoint (boxAround (x i) (L i)) (boxAround (x j) (L j)))) :
    (siteLaw p).real (⋂ i, fullPlaneArm (x i) (L i)) =
      ∏ i, (siteLaw p).real (fullPlaneArm (x i) (L i)) := by
  let D (i : ι) := boxAround (x i) (L i)
  let Φ := infiniteSiteDissection (A := Bool) (maskEquiv D hD)
  let μe := Measure.infinitePi (fun _ : maskBlock D (none : Option ι) => bernoulliMeasure true false p)
  let μi := fun i : ι => Measure.infinitePi (fun _ : maskBlock D (some i) => bernoulliMeasure true false p)
  let E (i : ι) : Set (maskBlock D (some i) → Bool) := localBoxArm (x i) (L i)
  have hE (i) : MeasurableSet (E i) := measurableSet_localBoxArm (x i) (L i)
  have hΦ : MeasurePreserving Φ (siteLaw p) (μe.prod (Measure.pi μi)) :=
    measurePreserving_infiniteSiteDissection (fun _ : Site => bernoulliMeasure true false p) (maskEquiv D hD)
  have he : (⋂ i, fullPlaneArm (x i) (L i)) = Φ ⁻¹' (univ ×ˢ Set.pi univ E) := by
    ext ω
    simp only [mem_iInter,Set.mem_preimage,Set.mem_prod,Set.mem_univ,true_and,Set.mem_pi]
    constructor
    · intro h i _
      have hi := h i
      rw [fullPlaneArm_eq_preimage_box] at hi
      exact hi
    · intro h i
      rw [fullPlaneArm_eq_preimage_box]
      exact h i trivial
  have hμ (i : ι) : (siteLaw p).real (fullPlaneArm (x i) (L i)) = (μi i).real (E i) := by
    have hm : MeasurePreserving (fun ω : Config => fun z : maskBlock D (some i) => ω z.val) (siteLaw p) (μi i) :=
      ⟨Measurable.of_eval fun z => measurable_pi_apply z.val,Measure.infinitePi_map_restrict' _⟩
    rw [fullPlaneArm_eq_preimage_box]
    change (siteLaw p).real ((fun ω : Config => fun z : maskBlock D (some i) => ω z.val) ⁻¹' E i) = _
    rw [← map_measureReal_apply hm.measurable (hE i),hm.map_eq]
  rw [he,← map_measureReal_apply hΦ.measurable (MeasurableSet.univ.prod (MeasurableSet.univ_pi hE)),
    hΦ.map_eq,measureReal_def,Measure.prod_prod,measure_univ,one_mul,Measure.pi_pi,ENNReal.toReal_prod]
  simp_rw [hμ,measureReal_def]

def nearestArmFactor {ι : Type*} [Nontrivial ι] (p : Set.Icc (0 : ℝ) 1) (x : ι → Site) (i : ι) : ℝ :=
  if 0 < nearestArmRadius x i then (siteLaw p).real (fullPlaneArm (x i) (nearestArmRadius x i)) else 1

theorem jointOrigin_measure_le_prod_nearestArm {ι : Type*} [Fintype ι] [Nontrivial ι]
    (p : Set.Icc (0 : ℝ) 1) (x : ι → Site) :
    (siteLaw p).real (jointOrigin x) ≤ ∏ i, nearestArmFactor p x i := by
  let J := {i : ι // 0 < nearestArmRadius x i}
  have hD : Pairwise (fun i j : J =>
      Disjoint (boxAround (x i.val) (nearestArmRadius x i.val)) (boxAround (x j.val) (nearestArmRadius x j.val))) :=
    fun i j h => nearestArmBoxes_disjoint x (fun he => h (Subtype.ext he)) i.property
  have hPro := fullPlaneArms_iInter_eq_prod p (fun i : J => x i.val) (fun i => nearestArmRadius x i.val) hD
  have hSub : jointOrigin x ⊆ ⋂ i : J, fullPlaneArm (x i.val) (nearestArmRadius x i.val) :=
    fun _ h => mem_iInter.mpr fun i => jointOrigin_subset_nearestArm x i.val h
  refine (measureReal_mono hSub).trans_eq (hPro.trans ?_)
  let f (i : ι) := (siteLaw p).real (fullPlaneArm (x i) (nearestArmRadius x i))
  change (∏ i : J, f i.val) = _
  rw [show (Finset.univ : Finset J) = (Finset.univ : Finset ι).subtype (fun i => 0 < nearestArmRadius x i) by
    ext i; simp,Finset.prod_subtype_eq_prod_filter,Finset.prod_filter]
  rfl

theorem nearestArmFactor_le_weight {ι : Type*} [Nontrivial ι]
    (p : Set.Icc (0 : ℝ) 1) (x : ι → Site) (i : ι) {K : ℝ} (hK : 0 ≤ K)
    (hArm : 0 < nearestArmRadius x i →
      (siteLaw p).real (fullPlaneArm (x i) (nearestArmRadius x i)) ≤
        K * (nearestArmRadius x i : ℝ)^(-armExponent)) :
    nearestArmFactor p x i ≤ max K 1 * (8 : ℝ)^armExponent *
      (1+(nearestLatticeDist x i : ℝ))^(-armExponent) := by
  let d := nearestLatticeDist x i
  let r := nearestArmRadius x i
  have hExp : 0 ≤ armExponent := by norm_num [armExponent]
  have hD : 0 < 1+(d : ℝ) := by positivity
  have hPow₀ : 0 ≤ (1+(d : ℝ))^(-armExponent) := by positivity
  have h8 : 0 < (8 : ℝ) := by norm_num
  have he : ((1+(d : ℝ))/8)^(-armExponent) =
      (8 : ℝ)^armExponent * (1+(d : ℝ))^(-armExponent) := by
    rw [Real.div_rpow hD.le h8.le,Real.rpow_neg h8.le,div_inv_eq_mul,mul_comm]
  unfold nearestArmFactor
  change (if 0 < r then (siteLaw p).real (fullPlaneArm (x i) r) else 1) ≤
    max K 1 * (8 : ℝ)^armExponent * (1+(d : ℝ))^(-armExponent)
  split_ifs with h
  · have hh : 1 + d ≤ 8*r := by
      change 0 < d/4 at h
      change 1+d ≤ 8*(d/4)
      omega
    have hLe : (1+(d : ℝ))/8 ≤ (r : ℝ) := (div_le_iff₀ h8).mpr (by exact_mod_cast (show 1+d ≤ r*8 by omega))
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hLe (neg_nonpos.mpr hExp)
    rw [he] at hpow
    refine (hArm h).trans ((mul_le_mul_of_nonneg_left hpow hK).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hPow₀
  · have hd : d ≤ 3 := by
      change ¬ 0 < d/4 at h
      omega
    have hD8 : 1+(d : ℝ) ≤ 8 := by exact_mod_cast (show 1+d ≤ 8 by omega)
    have hpow := Real.rpow_le_rpow hD.le hD8 hExp
    rw [mul_assoc,Real.rpow_neg hD.le,← div_eq_mul_inv,← mul_div_assoc]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hD _)).mpr
    rw [one_mul]
    exact hpow.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))

/-- The actual R404 tuple probability bound, with R-uniform arm
costs at all sites, including the anchor and repeated entries.
The tested positive scales are no larger than the truncation radius
and do not use any exterior asymptotic or annular event. -/
theorem jointOrigin_measure_le_nearest_weight {ι : Type*} [Fintype ι] [Nontrivial ι] {R : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (x : ι → Site) (hx : ∀ i, x i ∈ boxAround 0 R)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ R →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) :
    (siteLaw p).real (jointOrigin x) ≤
      (max K 1 * (8 : ℝ)^armExponent) ^ Fintype.card ι *
        ∏ i, (1+(nearestLatticeDist x i : ℝ))^(-armExponent) := by
  refine (jointOrigin_measure_le_prod_nearestArm p x).trans ?_
  have hF (i : ι) : nearestArmFactor p x i ≤ max K 1 * (8 : ℝ)^armExponent *
      (1+(nearestLatticeDist x i : ℝ))^(-armExponent) := by
    refine nearestArmFactor_le_weight p x i hK fun h => ?_
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius h]
    exact hArm _ h (nearestArmRadius_le_of_box x hx i)
  calc
    _ ≤ ∏ i, (max K 1 * (8 : ℝ)^armExponent) *
        (1+(nearestLatticeDist x i : ℝ))^(-armExponent) :=
      Finset.prod_le_prod₀ (fun i _ => by unfold nearestArmFactor; split_ifs <;> positivity) fun i _ => hF i
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

#print axioms jointOrigin_subset_nearestArm
#print axioms fullPlaneArms_iInter_eq_prod
#print axioms jointOrigin_measure_le_nearest_weight

end KiwiLean.R404.Triangular
