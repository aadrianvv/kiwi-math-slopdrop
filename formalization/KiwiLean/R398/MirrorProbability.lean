import KiwiLean.R398.MirrorFresh
import KiwiLean.R398.SkewTranslate

/-! Marginalization of fresh bits, exact lowest-crossing records,
and Harris give the actual mirror-doubling crossing inequality. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
open scoped ENNReal Classical BigOperators
noncomputable section

private def projectedTest (V : Set Site) (T : Set Config) : Set Config :=
  {ω | ∃ ν ∈ T, ∀ z ∈ V, ω z = ν z}

private theorem projectedTest_local (V : Set Site) (T : Set Config) : SiteLocal V (projectedTest V T) := by
  intro ω ν he
  constructor
  · rintro ⟨η,hη,h⟩
    exact ⟨η,hη,fun z hz => (he z hz).symm.trans (h z hz)⟩
  · rintro ⟨η,hη,h⟩
    exact ⟨η,hη,fun z hz => (he z hz).trans (h z hz)⟩

private theorem projectedTest_inter_lower {A V : Set Site} {E T H : Set Config}
    (fA : A.Finite) (fV : V.Finite) (hd : Disjoint A V) (loc : SiteLocal A E)
    (test : ∀ {ω ν : Config}, ω ∈ E → ν ∈ T → (∀ z ∈ V, ω z = ν z) → ω ∈ H) :
    (siteLaw critical).real E * (siteLaw critical).real T ≤ (siteLaw critical).real (E ∩ H) := by
  let μ := siteLaw critical
  let P := projectedTest V T
  have pLow : μ.real T ≤ μ.real P := measureReal_mono (fun _ h => ⟨_,h,fun _ _ => rfl⟩)
  have independ : μ.real (E ∩ P) = μ.real E * μ.real P := by
    simp only [measureReal_def,← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal (local_independent fA fV hd (fun ω ν he => loc (ω := ω) (ν := ν) he)
      (fun ω ν he => projectedTest_local V T (ω := ω) (ν := ν) he))
  have sub : E ∩ P ⊆ E ∩ H := by rintro ω ⟨h,ν,hν,he⟩; exact ⟨h,test h hν he⟩
  exact ((mul_le_mul_of_nonneg_left pLow measureReal_nonneg).trans independ.symm.le).trans (measureReal_mono sub)

theorem lowest_record_hook_lower {s : ℕ} (M : RectangleCrossing.MirrorFrame s) :
    (siteLaw critical).real (M.g.onBoardLowest M.original) * (1/2) ≤
      (siteLaw critical).real (M.g.onBoardLowest M.original ∩ rightHook M.l M.seam M.r M.lo M.hi) := by
  have fA : (M.original ∩ M.g.lowerSites).Finite := (finite_skewSites _ _ _ _).subset inter_subset_left
  have fV : M.fresh.Finite := (finite_skewSites _ _ _ _).subset (fun _ h => h.1)
  exact (mul_le_mul_of_nonneg_left M.trial_lower measureReal_nonneg).trans
    (projectedTest_inter_lower fA fV M.fresh_disjoint_lower_read (M.g.onBoardLowest_local M.original)
      (fun hν ht he => M.hook_of_trial hν.2.1 he ht))

private theorem skewOpens_mono {ω ν : Config} (h : ω ≤ ν) : openSites ω ⊆ openSites ν := by
  intro z hz
  have le : ω z ≤ ν z := h z
  change ω z = true at hz
  change ν z = true
  rw [hz] at le
  by_contra hn
  rw [Bool.eq_false_of_not_eq_true hn] at le
  exact (by decide : ¬ true ≤ false) le

private theorem skewOpens_congr {D : Set Site} {ω ν : Config} (he : ∀ z ∈ D, ω z = ν z) :
    openSites ω ∩ D = openSites ν ∩ D := by
  ext z
  exact ⟨fun h => ⟨(he z h.2).symm.trans h.1,h.2⟩,fun h => ⟨(he z h.2).trans h.1,h.2⟩⟩

theorem rightHook_local (l a r lo hi : ℤ) :
    SiteLocal (skewSites l r lo hi) (rightHook l a r lo hi) := by
  intro ω ν he
  simp only [rightHook,mem_ofPred_eq]
  rw [show openSites ω ∩ skewSites l r lo hi = openSites ν ∩ skewSites l r lo hi from skewOpens_congr he]

theorem leftHook_local (l a r lo hi : ℤ) :
    SiteLocal (skewSites l r lo hi) (leftHook l a r lo hi) := by
  intro ω ν he
  simp only [leftHook,mem_ofPred_eq]
  rw [show openSites ω ∩ skewSites l r lo hi = openSites ν ∩ skewSites l r lo hi from skewOpens_congr he]

theorem rightHook_upper (l a r lo hi : ℤ) : IsUpperSet (rightHook l a r lo hi) := by
  rintro ω ν h ⟨x,y,hx,p,hy⟩
  exact ⟨x,y,hx,p.mono (inter_subset_inter_left _ (skewOpens_mono h)),hy⟩

theorem leftHook_upper (l a r lo hi : ℤ) : IsUpperSet (leftHook l a r lo hi) := by
  rintro ω ν h ⟨x,y,hx,p,hy⟩
  exact ⟨x,y,hx,p.mono (inter_subset_inter_left _ (skewOpens_mono h)),hy⟩

private theorem skewAcross_iff_crosscut {s : ℕ} (hs : 0 < s) {lo hi : ℤ}
    (box : skewSites (s:ℤ) (2*(s:ℤ)) lo hi ⊆ attachmentRectangle s) :
    skewAcross (s:ℤ) (2*(s:ℤ)) lo hi =
      {ω | ∃ g : RectangleCrossing s,
        g.vertices ⊆ skewSites (s:ℤ) (2*(s:ℤ)) lo hi ∧ g.allOpen ω} := by
  ext ω
  constructor
  · rintro ⟨x,y,hx,hy,p⟩
    obtain ⟨g,hg⟩ := RectangleCrossing.exists_vertices_subset_of_walk (inter_subset_right.trans box) hs hx hy p
    exact ⟨g,fun _ hz => (hg hz).2,fun _ hz => (hg hz).1⟩
  · rintro ⟨g,hg,ho⟩
    have H := g.vertices_connected (x := g.path 0) ⟨0,rfl⟩ (show g.path (Fin.last (g.length+1)) ∈ g.vertices from ⟨_,rfl⟩)
    have sub : g.vertices ⊆ openSites ω ∩ skewSites (s:ℤ) (2*(s:ℤ)) lo hi :=
      fun _ hz => ⟨ho hz,hg hz⟩
    exact ⟨_,_,g.left,g.right,H.mono sub⟩

theorem skew_right_hook_lower {s : ℕ} (hs : 0 < s) (lo hi : ℤ)
    (box : skewSites (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2) ⊆ attachmentRectangle s) :
    (siteLaw critical).real (skewAcross (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2)) / 2 ≤
      (siteLaw critical).real (rightHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi) := by
  let μ := siteLaw critical
  let D := skewSites (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2)
  let H := rightHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  let E (T : RectangleCrossing.CrossingTrace s) := (RectangleCrossing.canonicalCrossing T).onBoardLowest D
  have finD := finite_skewSites (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2)
  have pair := RectangleCrossing.onBoardLowest_pairwiseDisjoint hs D
  have meas (T : RectangleCrossing.CrossingTrace s) : MeasurableSet (E T) :=
    ((RectangleCrossing.canonicalCrossing T).onBoardLowest_local D).measurableSet (finD.subset inter_subset_left)
  have mH := (rightHook_local (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi).measurableSet
    (finite_skewSites (s:ℤ) (3*(s:ℤ)) lo hi)
  have part : (⋃ T, E T) = skewAcross (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2) :=
    (RectangleCrossing.onBoardLowest_partition hs D).trans (skewAcross_iff_crosscut hs box).symm
  have each (T : RectangleCrossing.CrossingTrace s) : μ.real (E T)*(1/2) ≤ μ.real (E T ∩ H) := by
    let g := RectangleCrossing.canonicalCrossing T
    by_cases h : g.vertices ⊆ D
    · let M : RectangleCrossing.MirrorFrame s := ⟨hs,g,lo,hi,fun z hz => (h hz).2.2⟩
      exact lowest_record_hook_lower M
    · have hE : E T = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun _ hz => h hz.1)
      simp [hE]
  have pair' : Pairwise (fun i j => Disjoint (E i ∩ H) (E j ∩ H)) :=
    fun i j h => (pair h).mono inter_subset_left inter_subset_left
  rw [← part,measureReal_iUnion_fintype pair meas,div_eq_mul_inv,Finset.sum_mul]
  have bound : ∑ i, μ.real (E i ∩ H) ≤ μ.real H := by
    rw [← measureReal_iUnion_fintype pair' (fun i => (meas i).inter mH)]
    exact measureReal_mono (iUnion_subset (fun _ => inter_subset_right))
  simpa only [one_div] using (Finset.sum_le_sum (fun i _ => each i)).trans bound

/-- Literal Werner–Smirnov mirror doubling on the skew boards. The
two extra height rows on each side permit exact lattice terminals. -/
theorem skew_mirror_doubling {s : ℕ} (hs : 0 < s) (lo hi : ℤ)
    (box : skewSites (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2) ⊆ attachmentRectangle s)
    (height : ∀ z ∈ skewSites (s:ℤ) (3*(s:ℤ)) lo hi, -(6*(s:ℤ)) ≤ z.2 ∧ z.2 < 6*(s:ℤ)) :
    ((siteLaw critical).real (skewAcross (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2))/2)^2 ≤
      (siteLaw critical).real (skewAcross (s:ℤ) (3*(s:ℤ)) lo hi) := by
  let μ := siteLaw critical
  let R := rightHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  let L := leftHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  let t := μ.real (skewAcross (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2))/2
  have tn : 0 ≤ t := div_nonneg measureReal_nonneg (by norm_num)
  have pR : t ≤ μ.real R := skew_right_hook_lower hs lo hi box
  have fD := finite_skewSites (s:ℤ) (3*(s:ℤ)) lo hi
  have eR := rightHook_local (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  have eL := leftHook_local (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  have uR := rightHook_upper (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  have uL := leftHook_upper (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi
  have equal := ((measurePreserving_reflectSkewConfig (2*(s:ℤ)) critical).measureReal_preimage
    (eR.measurableSet fD).nullMeasurableSet).symm
  have sub : reflectSkewConfig (2*(s:ℤ)) ⁻¹' R ⊆ L := by
    intro ω h
    exact leftHook_of_reflect_rightHook (by omega) h
  have pL : t ≤ μ.real L := (pR.trans equal.le).trans (measureReal_mono sub)
  rw [show (μ.real (skewAcross (s:ℤ) (2*(s:ℤ)) (lo+2) (hi-2))/2)^2 = t*t by exact pow_two _]
  exact ((mul_le_mul pR pL tn measureReal_nonneg).trans
    (critical_harris fD fD uR uL eR eL)).trans (measureReal_mono (skew_hooks_glue_original hs height))

#print axioms lowest_record_hook_lower
#print axioms skew_mirror_doubling

end
end KiwiLean.R398.Arm

