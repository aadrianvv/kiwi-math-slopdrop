import KiwiLean.R398.CircuitRecord

/-! Literal finite annular reach from the inner disk to a lattice box
layer. One RSW circuit and one fixed-aspect crossing extend the layer
32n to 257n at uniformly bounded cost. No guessed quasi-multiplicative
comparison is supplied. -/

namespace KiwiLean.R398.Arm

open Set Real MeasureTheory
open KiwiLean.R404.Triangular
noncomputable section

def radialTrialArm (L : ℝ) (r : ℕ) : Set Config :=
  {ω | ∃ x ∈ disk L, ∃ y, siteRadius y = r ∧ Walk (openSites ω ∩ boxAround 0 r) x y}

theorem radialTrialArm_local (L : ℝ) (r : ℕ) :
    SiteLocal (boxAround 0 r) (radialTrialArm L r) := by
  intro ω ν he
  have hh : openSites ω ∩ boxAround 0 r = openSites ν ∩ boxAround 0 r := by
    ext x
    exact ⟨fun h => ⟨(he x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he x h.2).trans h.1,h.2⟩⟩
  change (∃ x ∈ disk L, ∃ y, siteRadius y = r ∧ Walk (openSites ω ∩ boxAround 0 r) x y) ↔ _
  rw [hh]
  rfl

theorem radialTrialArm_upper (L : ℝ) (r : ℕ) : IsUpperSet (radialTrialArm L r) := by
  rintro ω ν h ⟨x,hx,y,hy,hw⟩
  refine ⟨x,hx,y,hy,?_⟩
  apply hw.mono
  intro z hz
  refine ⟨?_,hz.2⟩
  change ν z = true
  have hh := h z
  have hs : ω z = true := hz.1
  rw [hs] at hh
  by_contra hn
  rw [Bool.eq_false_of_not_eq_true hn] at hh
  exact (by decide : ¬ true ≤ false) hh

theorem walk_prefix_radial {U : Set Site} {x y : Site} (h : Walk U x y) {r : ℕ}
    (hx : siteRadius x ≤ r) (hy : r ≤ siteRadius y) :
    ∃ z, siteRadius z = r ∧ Walk (U ∩ boxAround 0 r) x z := by
  have stop (y : Site) (w : Walk U x y) :
      (∃ z, siteRadius z = r ∧ Walk (U ∩ boxAround 0 r) x z) ∨
        (siteRadius y < r ∧ Walk (U ∩ boxAround 0 r) x y) := by
    obtain ⟨hxU,hw⟩ := w
    induction hw with
    | refl =>
      by_cases he : siteRadius x = r
      · exact Or.inl ⟨x,he,Walk.refl ⟨hxU,mem_boxAround_zero.mpr hx⟩⟩
      · exact Or.inr ⟨lt_of_le_of_ne hx he,Walk.refl ⟨hxU,mem_boxAround_zero.mpr hx⟩⟩
    | @tail a b _ e ih =>
      rcases ih with ok | ⟨ha,wa⟩
      · exact Or.inl ok
      · have hb := adjacent_siteRadius_le e.1
        have hbr : siteRadius b ≤ r := by omega
        have wb := wa.tail e.1 ⟨e.2,mem_boxAround_zero.mpr hbr⟩
        by_cases he : siteRadius b = r
        · exact Or.inl ⟨b,he,wb⟩
        · exact Or.inr ⟨lt_of_le_of_ne hbr he,wb⟩
  exact (stop y h).resolve_right (fun hc => hc.1.not_ge hy)

theorem insideReach_subset_radialTrialArm {I : Set Site} {L : ℝ} {r : ℕ}
    (hL : disk L ⊆ boxAround 0 r) (hr : boxAround 0 r ⊆ I) :
    insideReach I L ⊆ radialTrialArm L r := by
  rintro ω ⟨x,hx,hxi,t,ht,w,q,hq,adj⟩
  have ht' : r ≤ siteRadius t := by
    by_contra! h
    apply hq
    apply hr
    exact mem_boxAround_zero.mpr (by linarith [adjacent_siteRadius_le adj])
  obtain ⟨z,hz,hwalk⟩ := walk_prefix_radial (w.mono inter_subset_left) (mem_boxAround_zero.mp (hL hx)) ht'
  exact ⟨x,hx,z,hz,hwalk⟩

theorem radialTrialArm_subset_insideReach {I : Set Site} {L : ℝ} {r R : ℕ}
    (hL : disk L ⊆ I) (hI : I ⊆ boxAround 0 R) (hR : R < r) :
    radialTrialArm L r ⊆ insideReach I L := by
  rintro ω ⟨x,hx,y,hy,w⟩
  have hyI : y ∉ I := fun h => hR.not_ge (hy ▸ mem_boxAround_zero.mp (hI h))
  obtain ⟨t,ht,wt,q,hq,adj⟩ := walk_to_exit (hL hx) (w.mono inter_subset_left) hyI
  exact ⟨x,hx,hL hx,t,ht,wt,q,hq,adj⟩

private theorem strip_start_inside_box {n r : ℕ} {x : Site} (hx : x ∈ strip n)
    (hx₀ : x.1 = 0) (h : n ≤ r) : x ∈ boxAround 0 r := by
  simp only [boxAround_eq_prod,Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub,mem_prod,mem_Icc]
  obtain ⟨_,_,hl,hu⟩ := hx
  exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩⟩

private theorem strip_end_far {n : ℕ} {y : Site} (hy : y.1 = (803*n:ℕ)) :
    803*n ≤ siteRadius y := by
  change _ ≤ max y.1.natAbs y.2.natAbs
  rw [hy,Int.natAbs_natCast]
  exact le_max_left _ _

theorem radialTrialArm_extend_subset {L : ℝ} {n : ℕ} (hn : 1 ≤ n) (hL : disk L ⊆ boxAround 0 n) :
    radialTrialArm L (32*n) ∩ (openCircuit (9*n) (20*n) ∩ stripCross n) ⊆
      radialTrialArm L (257*n) := by
  rintro ω ⟨⟨a,ha,b,hb,wab⟩,⟨⟨C,hC,hAnn⟩,⟨x,y,hx,hy,wxy⟩⟩⟩
  obtain ⟨hIn,hOut⟩ := C.annular_inside_sandwich hC (fun z hz => (hAnn z hz).1)
    (fun z hz => (hAnn z hz).2.1)
  have hCwhite : C.vertices ⊆ openSites ω := fun z hz => (hAnn z hz).2.2
  have haI : a ∈ C.inside 0 := hIn (by
    apply mem_boxAround_zero.mpr
    have := mem_boxAround_zero.mp (hL ha)
    omega)
  have hbI : b ∉ C.inside 0 := by
    intro h
    have := mem_boxAround_zero.mp (hOut h)
    omega
  have hxI : x ∈ C.inside 0 := hIn (strip_start_inside_box wxy.1.2 hx (by omega))
  have hyI : y ∉ C.inside 0 := by
    intro h
    have hh := mem_boxAround_zero.mp (hOut h)
    have h := strip_end_far hy
    omega
  obtain ⟨z,hz,waz⟩ := walk_hits_circuit (wab.mono inter_subset_left) haI hbI
  obtain ⟨v,hv,wxv⟩ := walk_hits_circuit (wxy.mono inter_subset_left) hxI hyI
  have way : Walk (openSites ω) a y :=
    waz.trans (((C.walk_vertices hz hv).mono hCwhite).trans
      ((walk_reverse wxv).trans (wxy.mono inter_subset_left)))
  obtain ⟨u,hu,wu⟩ := walk_prefix_radial way
    ((mem_boxAround_zero.mp (hL ha)).trans (by omega)) ((show 257*n ≤ 803*n by omega).trans (strip_end_far hy))
  exact ⟨a,ha,u,hu,wu⟩

theorem radialTrialArm_extend_probability {p L : ℝ} (hrs : AttachmentRSW p)
    {n : ℕ} (hn : 1 ≤ n) (hL : disk L ⊆ boxAround 0 n) :
    p^2*(siteLaw critical).real (radialTrialArm L (32*n)) ≤
      (siteLaw critical).real (radialTrialArm L (257*n)) := by
  have ha := critical_harris (finite_boxAround 0 (20*n))
    ((finite_boxAround 0 (803*n)).subset (strip_subset_box n))
    (openCircuit_upper (9*n) (20*n)) (stripCross_upper n) (openCircuit_local _ _) (stripCross_local _)
  have hh : p*p ≤ (siteLaw critical).real (openCircuit (9*n) (20*n) ∩ stripCross n) :=
    (mul_le_mul (hrs.inner n hn) (hrs.across n hn) hrs.pos.le measureReal_nonneg).trans ha
  have hh' := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (siteLaw critical).real (radialTrialArm L (32*n)) from measureReal_nonneg)
  have hb := critical_harris (finite_boxAround 0 (32*n))
    ((finite_boxAround 0 (20*n)).union ((finite_boxAround 0 (803*n)).subset (strip_subset_box n)))
    (radialTrialArm_upper L _) ((openCircuit_upper (9*n) (20*n)).inter (stripCross_upper n))
    (radialTrialArm_local L _) ((openCircuit_local _ _).inter (stripCross_local _))
  have hprod : p^2*(siteLaw critical).real (radialTrialArm L (32*n)) ≤
      (siteLaw critical).real (radialTrialArm L (32*n)) *
        (siteLaw critical).real (openCircuit (9*n) (20*n) ∩ stripCross n) := by
    convert hh' using 1; ring
  exact hprod.trans (hb.trans (measureReal_mono (radialTrialArm_extend_subset hn hL)))

end
end KiwiLean.R398.Arm
