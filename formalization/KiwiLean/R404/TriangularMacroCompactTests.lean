import KiwiLean.R404.TriangularMultipointLimitInputs

/-! Compact localization of the literal macroscopic tests required
by R404 §3 (6). The negative cutoff in the numerator already
prevents an excursion of any pair connection from the origin disk.
No whole-plane spatial tightness or RSW argument is needed for
localizing these particular joint probabilities. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators Topology

namespace KiwiLean.R404.Triangular

def OpenBetweenIn (ω : Config) (W A B : Set Site) : Prop :=
  ∃ x ∈ A, ∃ y ∈ B, Walk (openSites ω ∩ W) x y

theorem OpenBetweenIn.to_openBetween {ω : Config} {W A B : Set Site}
    (h : OpenBetweenIn ω W A B) : OpenBetween ω A B := by
  obtain ⟨x,hx,y,hy,hw⟩ := h
  exact ⟨x,hx,y,hy,hw.mono inter_subset_left⟩

theorem readsColors_openBetweenIn (W A B : Set Site) :
    ReadsColors W {ω | OpenBetweenIn ω W A B} := by
  intro ω ω' he
  have hh : openSites ω ∩ W = openSites ω' ∩ W := by
    ext x
    constructor
    · rintro ⟨hx,hW⟩
      exact ⟨(he hW).symm.trans hx,hW⟩
    · rintro ⟨hx,hW⟩
      exact ⟨(he hW).trans hx,hW⟩
  simp only [mem_ofPred_eq,OpenBetweenIn,hh]

theorem Walk.restrict_if_reachable {U W : Set Site} {x y : Site} (h : Walk U x y)
    (hW : ∀ z, Walk U x z → z ∈ W) : Walk (U ∩ W) x y := by
  obtain ⟨hx,hp⟩ := h
  induction hp with
  | refl => exact Walk.refl ⟨hx,hW x (Walk.refl hx)⟩
  | @tail a t hp he ih =>
    exact ih.tail he.1 ⟨he.2,hW t ⟨hx,hp.tail he⟩⟩

theorem openBetween_in_of_no_cutoff {ω : Config} {W A B F : Set Site}
    (hW : Fᶜ ⊆ W) (hNo : ¬OpenBetween ω A F) (h : OpenBetween ω A B) :
    OpenBetweenIn ω W A B := by
  obtain ⟨x,hx,y,hy,hw⟩ := h
  exact ⟨x,hx,y,hy,hw.restrict_if_reachable fun z hz => hW (fun hF => hNo ⟨x,hx,z,hF,hz⟩)⟩

theorem locatedDiskArm_iff_openBetweenIn {R a b : ℝ} (hR : 0 < R) (z : PhysicalPlane)
    (hab : a < b) {W : Set Site} (hW : locatedDisk R z (b+R⁻¹) ⊆ W) (ω : Config) :
    ω ∈ locatedDiskArm R z a b ↔ OpenBetweenIn ω W (locatedDisk R z a) (locatedExterior R z b) := by
  constructor
  · rintro ⟨x,hx,y,hy,hw⟩
    obtain ⟨t,ht,hw'⟩ := hw.first_exit_locatedDisk hR
      ((show dist (scaledEquilateral R x) z ≤ a from hx).trans_lt hab) hy
    exact ⟨x,hx,t,ht,hw'.mono (inter_subset_inter Subset.rfl hW)⟩
  · exact OpenBetweenIn.to_openBetween

def macroWindow (R Kcut : ℝ) : Set Site := locatedDisk R 0 (Kcut+1)

def boundedDiskArms {ι : Type*} (R Kcut ν b : ℝ) (z : ι → PhysicalPlane) : Set Config :=
  ⋂ i, {ω | OpenBetweenIn ω (macroWindow R Kcut) (locatedDisk R (z i) ν) (locatedExterior R (z i) b)}

def boundedDiskPairs {ι : Type*} (R Kcut δ : ℝ) (z : ι → PhysicalPlane) (o : ι) : Set Config :=
  ⋂ i : {i // i ≠ o}, {ω | OpenBetweenIn ω (macroWindow R Kcut)
    (locatedDisk R (z o) δ) (locatedDisk R (z i.val) δ)}

def boundedDiskExit {ι : Type*} (R Kcut δ : ℝ) (z : ι → PhysicalPlane) (o : ι) : Set Config :=
  {ω | OpenBetweenIn ω (macroWindow R Kcut) (locatedDisk R (z o) δ) (locatedExterior R 0 Kcut)}

theorem finite_macroWindow {R : ℝ} (hR : 0 < R) (Kcut : ℝ) : (macroWindow R Kcut).Finite :=
  finite_locatedDisk hR 0 _

theorem readsColors_boundedDiskArms {ι : Type*} (R Kcut ν b : ℝ) (z : ι → PhysicalPlane) :
    ReadsColors (macroWindow R Kcut) (boundedDiskArms R Kcut ν b z) := by
  intro ω ω' he
  simp only [boundedDiskArms,mem_iInter,readsColors_openBetweenIn _ _ _ he]

theorem readsColors_boundedDiskPairs {ι : Type*} (R Kcut δ : ℝ) (z : ι → PhysicalPlane) (o : ι) :
    ReadsColors (macroWindow R Kcut) (boundedDiskPairs R Kcut δ z o) := by
  intro ω ω' he
  simp only [boundedDiskPairs,mem_iInter,readsColors_openBetweenIn _ _ _ he]

theorem readsColors_boundedDiskExit {ι : Type*} (R Kcut δ : ℝ) (z : ι → PhysicalPlane) (o : ι) :
    ReadsColors (macroWindow R Kcut) (boundedDiskExit R Kcut δ z o) :=
  readsColors_openBetweenIn _ _ _

private theorem locatedDisk_subset_macroWindow {R Kcut b : ℝ} (hR : 1 ≤ R) {z : PhysicalPlane}
    (h : dist z 0 + b ≤ Kcut) :
    locatedDisk R z (b+R⁻¹) ⊆ macroWindow R Kcut := by
  intro x hx
  have hi : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  change dist (scaledEquilateral R x) z ≤ b+R⁻¹ at hx
  change dist (scaledEquilateral R x) 0 ≤ Kcut+1
  linarith only [dist_triangle (scaledEquilateral R x) z 0,hi,hx,h]

theorem jointLocatedDiskArms_eq_bounded {ι : Type*} {R Kcut ν b : ℝ} (hR : 1 ≤ R)
    (z : ι → PhysicalPlane) (hνb : ν < b) (hFar : ∀ i, dist (z i) 0+b ≤ Kcut) :
    jointLocatedDiskArms R ν b z = boundedDiskArms R Kcut ν b z := by
  ext ω
  simp only [jointLocatedDiskArms,boundedDiskArms,mem_iInter,mem_ofPred_eq]
  exact forall_congr' fun i => locatedDiskArm_iff_openBetweenIn (zero_lt_one.trans_le hR)
    (z i) hνb (locatedDisk_subset_macroWindow hR (hFar i)) ω

theorem joint_disk_macro_numerator_eq_bounded {ι : Type*}
    {R Kcut ν b δ : ℝ} (hR : 1 ≤ R) (z : ι → PhysicalPlane) (o : ι) (hz0 : z o = 0)
    (hνb : ν < b) (hνδ : ν ≤ δ) (hδcut : δ < Kcut) (hFar : ∀ i, dist (z i) 0+b ≤ Kcut) :
    jointLocatedDiskArms R ν b z ∩ euclideanProxyEvent R δ Kcut z o =
      boundedDiskArms R Kcut ν b z ∩ (boundedDiskPairs R Kcut δ z o ∩ (boundedDiskExit R Kcut δ z o)ᶜ) := by
  let W := macroWindow R Kcut
  let A := locatedDisk R (z o) δ
  let F := locatedExterior R 0 Kcut
  have hW : Fᶜ ⊆ W := by
    intro x hx
    change ¬ Kcut ≤ dist (scaledEquilateral R x) 0 at hx
    change dist (scaledEquilateral R x) 0 ≤ Kcut+1
    linarith only [lt_of_not_ge hx]
  have hExit (ω : Config) : OpenBetween ω A F ↔ ω ∈ boundedDiskExit R Kcut δ z o := by
    change OpenBetween ω (locatedDisk R (z o) δ) _ ↔ OpenBetweenIn ω W (locatedDisk R (z o) δ) _
    rw [hz0]
    exact locatedDiskArm_iff_openBetweenIn (zero_lt_one.trans_le hR) 0 hδcut
      (locatedDisk_subset_macroWindow hR (by simp)) ω
  ext ω
  rw [← jointLocatedDiskArms_eq_bounded hR z hνb hFar]
  change ((ω ∈ jointLocatedDiskArms R ν b z) ∧
    ((∀ i, OpenBetween ω A (locatedDisk R (z i) δ)) ∧ ¬OpenBetween ω A F)) ↔
    ((ω ∈ jointLocatedDiskArms R ν b z) ∧
      (ω ∈ boundedDiskPairs R Kcut δ z o ∧ ¬ω ∈ boundedDiskExit R Kcut δ z o))
  constructor
  · rintro ⟨hArms,hPairs,hNo⟩
    refine ⟨hArms,mem_iInter.mpr fun i => openBetween_in_of_no_cutoff hW hNo (hPairs i.val),?_⟩
    exact fun he => hNo ((hExit ω).mpr he)
  · rintro ⟨hArms,hPairs,hNo⟩
    refine ⟨hArms,?_,fun he => hNo ((hExit ω).mp he)⟩
    intro i
    by_cases hi : i = o
    · subst i
      obtain ⟨x,hx,_,_,hw⟩ := (mem_iInter.mp hArms o)
      have hxA : x ∈ locatedDisk R (z o) δ :=
        (show dist (scaledEquilateral R x) (z o) ≤ ν from hx).trans hνδ
      exact ⟨x,hxA,x,hxA,Walk.refl hw.1⟩
    · exact (show OpenBetweenIn ω W A (locatedDisk R (z i) δ) from mem_iInter.mp hPairs ⟨i,hi⟩).to_openBetween

#print axioms jointLocatedDiskArms_eq_bounded
#print axioms joint_disk_macro_numerator_eq_bounded

end KiwiLean.R404.Triangular
