import KiwiLean.R404.TriangularInsideOutCouplingIteration

/-! R404: instantiate the exact inside-out ladder at mesh 1/R, with
old radius ceil(16Rν), eightfold search and sixty-fourfold trial,
up to the literal Euclidean δ-disk. Its failure probability is an
actual power of ν/δ, from ordinary uniform RSW and a displayed
fixed-factor open-arm comparison, not a supplied coupling. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter KiwiLean.R398
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

private theorem eqRadius_le_two_latticeRadius (s : Site) :
    euclideanRadius s ≤ 2*(siteRadius s:ℝ) := by
  let a := (s.1 : ℝ)
  let b := (s.2 : ℝ)
  let m := (siteRadius s : ℝ)
  have hc (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    simpa only [Int.cast_natCast,Int.cast_abs] using congrArg (fun q : ℤ => (q:ℝ)) (Int.natCast_natAbs z)
  have ha : |a| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_left s.1.natAbs s.2.natAbs)
  have hb : |b| ≤ m := by rw [← hc]; dsimp [m,siteRadius]; exact_mod_cast (le_max_right s.1.natAbs s.2.natAbs)
  have hm : 0 ≤ m := by positivity
  have ha₂ := (sq_le_sq₀ (abs_nonneg a) hm).2 ha
  have hb₂ := (sq_le_sq₀ (abs_nonneg b) hm).2 hb
  rw [sq_abs] at ha₂ hb₂
  have hab : a*b ≤ m*m := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hm)
  have he : euclideanRadius s ^ 2 = a^2+a*b+b^2 := euclideanRadius_sq s
  exact (sq_le_sq₀ (show 0 ≤ euclideanRadius s from norm_nonneg _) (by positivity)).mp
    (by nlinarith only [ha₂,hb₂,hab,he,sq_nonneg m])

def insideOutHistoryStart (R ν : ℝ) : ℕ := ⌈16*R*ν⌉₊
def insideOutHistoryScale (R ν : ℝ) (k : ℕ) : ℕ := insideOutHistoryStart R ν * 64^k
def insideOutBlockCount (ν δ : ℝ) : ℕ := ⌊Real.log (δ/(136*ν))/Real.log 64⌋₊
def insideOutSpatialCap (R δ : ℝ) : ℕ := ⌊R*δ/8⌋₊
def insideOutErrorExponent (q K : ℝ≥0) : ℝ := -Real.log (1-insideOutGain q q K)/Real.log 64

private theorem historyScale_mono (R ν : ℝ) : Monotone (insideOutHistoryScale R ν) :=
  fun _ _ h => Nat.mul_le_mul_left _ (pow_right_mono₀ (by norm_num : (1 : ℕ) ≤ 64) h)

private theorem blockCount_pow_le {ν δ : ℝ} (hν : 0 < ν) (hδ : 136*ν ≤ δ) :
    (64 : ℝ)^(insideOutBlockCount ν δ) ≤ δ/(136*ν) := by
  let X := δ/(136*ν)
  have hX : 1 ≤ X := (le_div_iff₀ (by positivity : 0 < 136*ν)).mpr (by simpa using hδ)
  have hLog : 0 < Real.log 64 := Real.log_pos (by norm_num)
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (64 : ℝ)^(Real.log X/Real.log 64) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le (div_nonneg (Real.log_nonneg hX) hLog.le))
    _ = _ := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 64)]
      rw [show Real.log 64*(Real.log X/Real.log 64) = Real.log X by field_simp [hLog.ne']]
      exact Real.exp_log (zero_lt_one.trans_le hX)

theorem insideOutGain_bounds {q K : ℝ≥0} (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ K) :
    0 < insideOutGain q q K ∧ insideOutGain q q K < 1 := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have hq₁' : (q:ℝ) < 1 := by exact_mod_cast hq₁
  have hK' : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hik : 0 < ((K:ℝ)⁻¹) := inv_pos.mpr (zero_lt_one.trans_le hK')
  have hik₁ : ((K:ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hK'
  refine ⟨by unfold insideOutGain; positivity,?_⟩
  have hh : insideOutGain q q K ≤ (q:ℝ)^3 := by
    unfold insideOutGain
    rw [show (q:ℝ)^3 = q*q*(1*q) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hik₁ hq'.le) (by positivity)
  exact hh.trans_lt (pow_lt_one₀ hq'.le hq₁' (by norm_num))

theorem insideOutErrorExponent_pos {q K : ℝ≥0} (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ K) :
    0 < insideOutErrorExponent q K := by
  obtain ⟨hpos,hlt⟩ := insideOutGain_bounds hq hq₁ hK
  exact div_pos (neg_pos.mpr (Real.log_neg (by linarith) (by linarith))) (Real.log_pos (by norm_num))

private theorem blockCount_failure_power {ν δ : ℝ} (hν : 0 < ν) (hδ : 136*ν ≤ δ)
    {q K : ℝ≥0} (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ K) :
    (1-insideOutGain q q K)^(insideOutBlockCount ν δ) ≤
      (1-insideOutGain q q K)⁻¹ * (136*ν/δ)^insideOutErrorExponent q K := by
  let X := δ/(136*ν)
  let Q : ℝ := 1-insideOutGain q q K
  let t := Real.log X/Real.log 64
  have hδ' : 0 < δ := (show 0 < 136*ν by positivity).trans_le hδ
  have hX : 0 < X := by dsimp [X]; positivity
  obtain ⟨hpos,hlt⟩ := insideOutGain_bounds hq hq₁ hK
  have hQ : 0 < Q := by dsimp [Q]; linarith
  have hQ₁ : Q ≤ 1 := by dsimp [Q]; linarith
  have hf : t-1 ≤ (⌊t⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have hInv : 136*ν/δ = X⁻¹ := by dsimp [X]; rw [inv_div]
  change Q^⌊t⌋₊ ≤ Q⁻¹ * _
  rw [← Real.rpow_natCast]
  calc
    _ ≤ Q^(t-1) := Real.rpow_le_rpow_of_exponent_ge hQ hQ₁ hf
    _ = Q⁻¹ * Q^t := by rw [Real.rpow_sub hQ,Real.rpow_one,div_eq_mul_inv,mul_comm]
    _ = _ := by
      rw [hInv]
      congr 1
      rw [Real.rpow_def_of_pos hQ,Real.rpow_def_of_pos (inv_pos.mpr hX),Real.log_inv]
      congr 1
      dsimp [t,insideOutErrorExponent,Q]
      ring

private theorem boxCap_subset_locatedDisk {R ν δ : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (hδ : 136*ν ≤ δ) {c : Site} {z : PhysicalPlane} (hc : c ∈ locatedDisk R z ν) :
    boxAround c (insideOutSpatialCap R δ) ⊆ locatedDisk R z δ := by
  intro x hx
  have hδ' : 0 < δ := (show 0 < 136*ν by positivity).trans_le hδ
  have hcap : (insideOutSpatialCap R δ : ℝ) ≤ R*δ/8 := Nat.floor_le (by positivity)
  have hloc : (latticeDist c x : ℝ) ≤ R*δ/8 :=
    (by exact_mod_cast (show latticeDist c x ≤ insideOutSpatialCap R δ from hx) :
      (latticeDist c x : ℝ) ≤ (insideOutSpatialCap R δ : ℝ)).trans hcap
  have hEx := eqRadius_le_two_latticeRadius (x-c)
  have hDist : dist (scaledEquilateral R x) (scaledEquilateral R c) ≤ δ/4 := by
    rw [dist_scaledEquilateral_eq hR,div_le_iff₀ hR]
    change (siteRadius (x-c) : ℝ) ≤ R*δ/8 at hloc
    linarith only [hEx,hloc]
  have hTri := dist_triangle (scaledEquilateral R x) (scaledEquilateral R c) z
  have hc' : dist (scaledEquilateral R c) z ≤ ν := hc
  change dist (scaledEquilateral R x) z ≤ δ
  linarith only [hTri,hDist,hc',hδ,hν]

theorem insideOutSuccess_has_locatedDisk_common_circuit {R ν δ : ℝ} (hR : 0 < R) (hν : 0 < ν)
    (hδ : 136*ν ≤ δ) {c : Site} {z : PhysicalPlane} (hc : c ∈ locatedDisk R z ν)
    {pair : Config × Config} (h : pair ∈ insideOutSuccess c (insideOutSpatialCap R δ)) :
    ∃ C : LatticeCycle, C.Surrounds c ∧ C.filled c ⊆ locatedDisk R z δ ∧
      Set.EqOn pair.1 pair.2 (C.inside c)ᶜ ∧
      C.vertices ⊆ openSites pair.1 ∧ C.vertices ⊆ openSites pair.2 := by
  obtain ⟨t,ht⟩ := mem_iUnion.mp h
  obtain ⟨C,hC⟩ := mem_iUnion.mp ht
  have hf : C.val.filled c ⊆ boxAround c t.val :=
    union_subset C.inside_subset_box C.boundary_subset_box
  have hCap : boxAround c t.val ⊆ boxAround c (insideOutSpatialCap R δ) :=
    fun _ h => (show latticeDist c _ ≤ t.val from h).trans t.property
  exact ⟨C.val,C.property.1,hf.trans (hCap.trans (boxCap_subset_locatedDisk hR hν hδ hc)),hC⟩

/-- Literal point-source versus inner-disk-source coupling from §3.
The common open circuit is inside the Euclidean δ-disk, with exterior
agreement. The only scale estimates supplied are unconditioned RSW
and the ordinary fixed-factor arm ratio on the displayed scales. -/
theorem insideOut_point_disk_coupling_power
    (p : Set.Icc (0 : ℝ) 1) {R ν δ b : ℝ} (hR : 0 < R) (hν : 0 < ν) (hRν : 1 ≤ R*ν)
    (hδ : 136*ν ≤ δ) (hB : δ < b) (c : Site) (z : PhysicalPlane) (hc : c ∈ locatedDisk R z ν)
    {q K : ℝ≥0} (hq : 0 < q) (hq₁ : q < 1) (hK : 1 ≤ K)
    (hPos : siteLaw p (locatedPointArm R c z b) ≠ 0)
    (hRSW : ∀ t : ℕ, 20 ≤ t → t ≤ insideOutSpatialCap R δ →
      (q : ℝ≥0∞) ≤ siteLaw p (openSurroundingCircuit c t))
    (hRatio : ∀ k < insideOutBlockCount ν δ,
      siteLaw p {ω | OpenBetween ω (boxAround c (8*insideOutHistoryScale R ν k+2)) (locatedExterior R z b)} ≤
        (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R z ((insideOutHistoryScale R ν k : ℝ)/(4*R)) b)) :
    ∃ γ : Measure (Config × Config), IsProbabilityMeasure γ ∧
      MeasurePreserving Prod.fst γ ((siteLaw p)[|locatedPointArm R c z b]) ∧
      MeasurePreserving Prod.snd γ ((siteLaw p)[|locatedDiskArm R z ν b]) ∧
      γ.real (insideOutSuccess c (insideOutSpatialCap R δ))ᶜ ≤
        (1-insideOutGain q q K)⁻¹ * (136*ν/δ)^insideOutErrorExponent q K := by
  let u := insideOutHistoryScale R ν
  let N := insideOutBlockCount ν δ
  let W := insideOutSpatialCap R δ
  have hb : 0 < b := by linarith only [hν,hδ,hB]
  have hνb : ν < b := by linarith only [hν,hδ,hB]
  have hδ' : 0 < δ := by linarith only [hν,hδ]
  have hBase₀ : 16*R*ν ≤ (insideOutHistoryStart R ν : ℝ) := Nat.le_ceil _
  have hBase₁ : (insideOutHistoryStart R ν : ℝ) ≤ 17*R*ν := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ 16*R*ν by positivity)
    change (insideOutHistoryStart R ν : ℝ) < 16*R*ν+1 at H
    linarith only [H,hRν]
  have hWide (k : ℕ) : u k ≤ u (k+1) := historyScale_mono R ν (Nat.le_succ k)
  have hu₀ (k : ℕ) : 16*R*ν ≤ (u k : ℝ) :=
    hBase₀.trans (by
      have h := historyScale_mono R ν (Nat.zero_le k)
      simp only [insideOutHistoryScale,pow_zero,mul_one] at h
      exact_mod_cast h)
  have hGrow (k : ℕ) : u (k+1) = 64*u k := by unfold u insideOutHistoryScale; rw [pow_succ]; ring
  have hN : (u N : ℝ) ≤ R*δ/8 := by
    unfold u insideOutHistoryScale
    push_cast
    calc
      _ ≤ (17*R*ν)*(δ/(136*ν)) := mul_le_mul hBase₁ (blockCount_pow_le hν hδ) (by positivity) (by positivity)
      _ = _ := by field_simp [hν.ne']; ring
  have hCap (k : ℕ) (hk : k ≤ N) : u k ≤ W := by
    apply (Nat.le_floor_iff (by positivity : 0 ≤ R*δ/8)).mpr
    exact (by exact_mod_cast (historyScale_mono R ν hk) : (u k : ℝ) ≤ (u N : ℝ)).trans hN
  have hRefIn (k : ℕ) : locatedDisk R z ((u k : ℝ)/(4*R)) ⊆ boxAround c (u k) := by
    intro x hx
    have hx' : dist (scaledEquilateral R x) z ≤ (u k : ℝ)/(4*R) := hx
    have hc' : dist (scaledEquilateral R c) z ≤ ν := hc
    have hTri := dist_triangle (scaledEquilateral R x) z (scaledEquilateral R c)
    rw [dist_comm z (scaledEquilateral R c),dist_scaledEquilateral_eq hR] at hTri
    have hDist : euclideanRadius (x-c)/R ≤ (u k : ℝ)/(4*R)+ν := hTri.trans (add_le_add hx' hc')
    have hEu := (div_le_iff₀ hR).mp hDist
    have hId : ((u k : ℝ)/(4*R)+ν)*R = (u k : ℝ)/4+ν*R := by field_simp [hR.ne']
    rw [hId] at hEu
    have hl := latticeRadius_le_twice_euclidean (x-c)
    have h : (siteRadius (x-c) : ℝ) ≤ (u k : ℝ) := by nlinarith only [hl,hEu,hu₀ k]
    change siteRadius (x-c) ≤ u k
    exact_mod_cast h
  have hRefRadius (k : ℕ) : ν ≤ (u k : ℝ)/(4*R) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*R)).mpr
    nlinarith only [hu₀ k,hν]
  have hStartIn : locatedDisk R z ν ⊆ boxAround c (u 0) :=
    fun _ hx => hRefIn 0 ((show dist (scaledEquilateral R _) z ≤ ν from hx).trans (hRefRadius 0))
  have hArmPos (α : ℝ) (hα : ν ≤ α) : siteLaw p (locatedDiskArm R z α b) ≠ 0 := by
    have hs : locatedPointArm R c z b ⊆ locatedDiskArm R z α b := by
      rintro ω ⟨x,hx,y,hy,hw⟩
      have hxc : x = c := Set.mem_singleton_iff.mp hx
      subst x
      exact ⟨c,(show dist (scaledEquilateral R c) z ≤ ν from hc).trans hα,y,hy,hw⟩
    exact ne_of_gt ((pos_iff_ne_zero.mpr hPos).trans_le (measure_mono hs))
  have hSep : Disjoint (locatedExterior R z b) (boxAround c W) :=
    (locatedDisk_disjoint_exterior (R := R) (a := z) (b := z) (r := δ) (by simpa using hB)).symm.mono
      Subset.rfl (boxCap_subset_locatedDisk hR hν hδ hc)
  let P : InsideOutLadder p R z b c N W q q K :=
    { radius := u
      search := fun k => 8*u k
      reference := fun k => (u k : ℝ)/(4*R)
      mono := historyScale_mono R ν
      search_large := fun k _ => by
        have hsz : (16 : ℝ) ≤ (u k : ℝ) := by nlinarith only [hu₀ k,hRν]
        have hsz' : 16 ≤ u k := by exact_mod_cast hsz
        omega
      history_smaller := fun k _ => by omega
      trial_larger := fun k _ => by
        have hsz : (16 : ℝ) ≤ (u k : ℝ) := by nlinarith only [hu₀ k,hRν]
        have hsz' : 16 ≤ u k := by exact_mod_cast hsz
        rw [hGrow]
        omega
      cap := fun k hk => hCap (k+1) (by omega)
      reference_small := fun k hk => by
        have hx := (historyScale_mono R ν hk.le)
        have hU : (u k : ℝ) ≤ R*δ/8 := (by exact_mod_cast hx : (u k : ℝ) ≤ (u N : ℝ)).trans hN
        apply (div_lt_iff₀ (by positivity : 0 < 4*R)).mpr
        have hExtra := mul_pos hR (sub_pos.mpr hB)
        have hδR := mul_pos hR hδ'
        nlinarith only [hU,hExtra,hδR]
      reference_inside := fun k _ => hRefIn k
      reference_pos := fun k _ => hArmPos _ (hRefRadius k)
      arm_ratio := fun k hk => by simpa only [Nat.add_assoc] using hRatio k hk
      search_rsw := fun k hk => by
        have hsz : (16 : ℝ) ≤ (u k : ℝ) := by nlinarith only [hu₀ k,hRν]
        have hsz' : 16 ≤ u k := by exact_mod_cast hsz
        have ht : 8*u k ≤ W := (show 8*u k ≤ u (k+1) by rw [hGrow]; omega).trans
          (hCap (k+1) (by omega))
        simpa only [ENNReal.coe_toReal,← measureReal_def] using
          ENNReal.toReal_mono (measure_ne_top (siteLaw p) _) (hRSW _ (by omega) ht)
      trial_rsw := fun k hk => by
        have hsz : (16 : ℝ) ≤ (u k : ℝ) := by nlinarith only [hu₀ k,hRν]
        have hsz' : 16 ≤ u k := by exact_mod_cast hsz
        exact hRSW _ (by rw [hGrow]; omega) (hCap (k+1) (by omega)) }
  have hRead₁ := readsColors_locatedPointArm hR
    ((show dist (scaledEquilateral R c) z ≤ ν from hc).trans_lt hνb)
  have hRead₂ := readsColors_locatedDiskArm hR z hνb
  have hSub₁ : ({c} : Set Site) ⊆ boxAround c (u 0) := fun x hx =>
    hStartIn ((Set.mem_singleton_iff.mp hx).symm ▸ hc)
  obtain ⟨γ,hProb,hFirst,hSecond,hFail⟩ := insideOut_coupling_over_ladder p hR z c hq₁.le hq₁.le hK P
    hSub₁ hStartIn hSep (finite_locatedDisk hR z _) (finite_locatedDisk hR z _) hRead₁ hRead₂
    hPos (hArmPos ν le_rfl)
  exact ⟨γ,hProb,hFirst,hSecond,hFail.trans (blockCount_failure_power hν hδ hq hq₁ hK)⟩

#print axioms insideOut_point_disk_coupling_power
#print axioms insideOutSuccess_has_locatedDisk_common_circuit

end KiwiLean.R404.Triangular
