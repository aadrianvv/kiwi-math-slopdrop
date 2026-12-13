import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Analysis.Convex.Join
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! A ray through a polytope cut out by finitely many inequalities has an
explicit closed feasible interval. An exterior apex forces a negative
support on the entering end and a positive support on the leaving end. -/
namespace KiwiLean.R001
open Set Finset
noncomputable section

def feasibleRadius {I : Type*} (a b : I → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ i, a i*t ≤ b i}

theorem feasibleRadius_endpoints {I : Type*} [Fintype I] (a b : I → ℝ)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hfeas : t₀ ∈ feasibleRadius a b)
    (houtside : ∃ i, b i < 0) (hbounded : BddAbove (feasibleRadius a b)) :
    ∃ (l u : ℝ) (i j : I), 0 < l ∧ l ≤ u ∧
      a i < 0 ∧ b i < 0 ∧ a i*l = b i ∧
      0 < a j ∧ 0 < b j ∧ a j*u = b j ∧
      feasibleRadius a b = Icc l u := by
  classical
  let L := univ.filter (fun i ↦ a i < 0)
  let U := univ.filter (fun i ↦ 0 < a i)
  obtain ⟨i₀,hi₀⟩ := houtside
  have ha₀ : a i₀ < 0 := by
    by_contra! h
    exact hi₀.not_ge ((mul_nonneg h ht₀.le).trans (hfeas.2 i₀))
  have hL : L.Nonempty := ⟨i₀,mem_filter.mpr ⟨mem_univ _,ha₀⟩⟩
  have hU : U.Nonempty := by
    by_contra h
    obtain ⟨B,hB⟩ := hbounded
    let T := max t₀ (B+1)
    have hT : T ∈ feasibleRadius a b := by
      refine ⟨ht₀.le.trans (le_max_left ..),?_⟩
      intro i
      have haI : a i ≤ 0 := by
        by_contra! hp
        exact h ⟨i,mem_filter.mpr ⟨mem_univ _,hp⟩⟩
      exact (mul_le_mul_of_nonpos_left (le_max_left t₀ (B+1)) haI).trans (hfeas.2 i)
    have hh := (le_max_right t₀ (B+1)).trans (hB hT)
    linarith
  obtain ⟨i,hi,hiM⟩ := Finset.exists_max_image L (fun i ↦ b i/a i) hL
  obtain ⟨j,hj,hjm⟩ := Finset.exists_min_image U (fun i ↦ b i/a i) hU
  let l := b i/a i
  let u := b j/a j
  have hai : a i < 0 := (mem_filter.mp hi).2
  have haj : 0 < a j := (mem_filter.mp hj).2
  have hli : a i*l = b i := by
    dsimp [l]
    field_simp [hai.ne]
  have huj : a j*u = b j := by
    dsimp [u]
    field_simp [haj.ne']
  have hlo : 0 < l :=
    (div_pos_of_neg_of_neg hi₀ ha₀).trans_le (hiM i₀ (mem_filter.mpr ⟨mem_univ _,ha₀⟩))
  have l_le : l ≤ t₀ := by
    apply (div_le_iff_of_neg hai).mpr
    rw [mul_comm]
    exact hfeas.2 i
  have le_u : t₀ ≤ u := by
    apply (le_div_iff₀ haj).mpr
    rw [mul_comm]
    exact hfeas.2 j
  refine ⟨l,u,i,j,hlo,l_le.trans le_u,hai,?_,hli,haj,?_,huj,?_⟩
  · rw [← hli]
    exact mul_neg_of_neg_of_pos hai hlo
  · exact (mul_pos haj ht₀).trans_le (hfeas.2 j)
  · ext t
    change (0 ≤ t ∧ ∀ i, a i*t ≤ b i) ↔ _
    constructor
    · intro ht
      refine ⟨(div_le_iff_of_neg hai).mpr ?_,(le_div_iff₀ haj).mpr ?_⟩
      · simpa only [mul_comm t (a i)] using ht.2 i
      · simpa only [mul_comm t (a j)] using ht.2 j
    · intro ht
      refine ⟨hlo.le.trans ht.1,fun v ↦ ?_⟩
      rcases lt_trichotomy (a v) 0 with hv | hv | hv
      · have hh := (hiM v (mem_filter.mpr ⟨mem_univ _,hv⟩)).trans ht.1
        exact (mul_comm t (a v)) ▸ (div_le_iff_of_neg hv).mp hh
      · simpa [hv] using hfeas.2 v
      · have hh := ht.2.trans (hjm v (mem_filter.mpr ⟨mem_univ _,hv⟩))
        exact (mul_comm t (a v)) ▸ (le_div_iff₀ hv).mp hh

section Geometry
variable {E I : Type*} [AddCommGroup E] [Module ℝ E]

/-- The polytope, expressed by its outward facet inequalities. -/
def inequalityBody (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∀ i, n i x ≤ b i}

def hiddenPyramids (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∃ i, 0 < b i ∧ ∃ y ∈ inequalityBody n b, n i y = b i ∧
    ∃ t ∈ Icc (0:ℝ) 1, t • y = x}

def visiblePyramids (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∃ i, b i < 0 ∧ ∃ y ∈ inequalityBody n b, n i y = b i ∧
    ∃ t ∈ Ico (0:ℝ) 1, t • y = x}

private theorem radius_iff_smul (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (x : E) (t : ℝ) :
    t ∈ feasibleRadius (fun i ↦ n i x) b ↔ 0 ≤ t ∧ t • x ∈ inequalityBody n b := by
  change (0 ≤ t ∧ ∀ i, n i x*t ≤ b i) ↔ 0 ≤ t ∧ ∀ i, n i (t • x) ≤ b i
  simp only [map_smul,smul_eq_mul,mul_comm (t:ℝ)]

/-- A signed decomposition at an exterior apex. The far endpoint is
included and the near endpoint is excluded from the subtracted region,
including when they coincide on a tangent ray. -/
theorem signed_radial_decomposition [Fintype I] (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hne : (inequalityBody n b).Nonempty) (hout : ∃ i, b i < 0)
    (hbound : ∀ x : E, x ≠ 0 → BddAbove (feasibleRadius (fun i ↦ n i x) b)) :
    inequalityBody n b = hiddenPyramids n b ∩ (visiblePyramids n b)ᶜ := by
  have hnz {x : E} (hx : x ∈ inequalityBody n b) : x ≠ 0 := by
    rintro rfl
    obtain ⟨i,hi⟩ := hout
    exact hi.not_ge (by simpa using hx i)
  have visibleZero : (0:E) ∈ visiblePyramids n b := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨l,u,i,j,hl,hlu,hi,hbi,he,hj,hbj,hje,hint⟩ :=
      feasibleRadius_endpoints (fun i ↦ n i x) b zero_lt_one
        ((radius_iff_smul n b x 1).mpr ⟨zero_le_one,by simpa using hx⟩) hout (hbound x (hnz hx))
    have hp : l • x ∈ inequalityBody n b :=
      ((radius_iff_smul n b x l).mp (hint.symm ▸ (show l ∈ Icc l u from ⟨le_rfl,hlu⟩))).2
    exact ⟨i,hbi,l • x,hp,by simpa [map_smul,smul_eq_mul,mul_comm l] using he,
      0,⟨le_rfl,zero_lt_one⟩,zero_smul _ _⟩
  ext x
  constructor
  · intro hx
    obtain ⟨l,u,i,j,hl,hlu,hi,hbi,he,hj,hbj,hje,hint⟩ :=
      feasibleRadius_endpoints (fun i ↦ n i x) b zero_lt_one
        ((radius_iff_smul n b x 1).mpr ⟨zero_le_one,by simpa using hx⟩) hout (hbound x (hnz hx))
    have h1 : (1:ℝ) ∈ Icc l u := hint ▸ ((radius_iff_smul n b x 1).mpr
      ⟨zero_le_one,by simpa using hx⟩)
    have hu : 0 < u := zero_lt_one.trans_le h1.2
    have huP : u • x ∈ inequalityBody n b :=
      ((radius_iff_smul n b x u).mp (hint.symm ▸ (show u ∈ Icc l u from ⟨hlu,le_rfl⟩))).2
    refine ⟨⟨j,hbj,u • x,huP,by simpa [map_smul,smul_eq_mul,mul_comm u] using hje,
      u⁻¹,⟨inv_nonneg.mpr hu.le,(inv_le_one₀ hu).mpr h1.2⟩,?_⟩,?_⟩
    · rw [smul_smul,inv_mul_cancel₀ hu.ne',one_smul]
    · rintro ⟨i,hbi,y,hy,hyI,t,ht,rfl⟩
      have hh := hx i
      rw [map_smul,smul_eq_mul,hyI] at hh
      exact (mul_lt_mul_of_neg_right ht.2 hbi).not_ge (by simpa using hh)
  · rintro ⟨⟨j,hbj,y,hy,hyJ,t,ht,rfl⟩,hnv⟩
    have htp : 0 < t := by
      by_contra! h
      have he : t=0 := le_antisymm h ht.1
      exact hnv (by simpa [he] using visibleZero)
    let x := t • y
    have hx0 : x ≠ 0 := smul_ne_zero htp.ne' (hnz hy)
    have ht₀ : t⁻¹ ∈ feasibleRadius (fun i ↦ n i x) b := by
      apply (radius_iff_smul n b x _).mpr
      refine ⟨inv_nonneg.mpr htp.le,?_⟩
      dsimp [x]
      rw [smul_smul,inv_mul_cancel₀ htp.ne',one_smul]
      exact hy
    obtain ⟨l,u,i,j',hl,hlu,hi,hbi,he,hj',hbj',hje,hint⟩ :=
      feasibleRadius_endpoints (fun i ↦ n i x) b (inv_pos.mpr htp) ht₀ hout (hbound x hx0)
    have hu : 1 ≤ u :=
      ((one_le_inv₀ htp).mpr ht.2).trans (show t⁻¹ ∈ Icc l u from hint ▸ ht₀).2
    change x ∈ inequalityBody n b
    by_cases hL : l ≤ 1
    · have h1 : (1:ℝ) ∈ Icc l u := ⟨hL,hu⟩
      simpa using ((radius_iff_smul n b x 1).mp (hint.symm ▸ h1)).2
    · have hlP : l • x ∈ inequalityBody n b :=
        ((radius_iff_smul n b x l).mp (hint.symm ▸ (show l ∈ Icc l u from ⟨le_rfl,hlu⟩))).2
      exfalso
      apply hnv
      refine ⟨i,hbi,l • x,hlP,by simpa [map_smul,smul_eq_mul,mul_comm l] using he,
        l⁻¹,⟨inv_nonneg.mpr hl.le,(inv_lt_one₀ hl).mpr (lt_of_not_ge hL)⟩,?_⟩
      rw [smul_smul,inv_mul_cancel₀ hl.ne',one_smul]

def supportFace (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (i : I) : Set E :=
  {y ∈ inequalityBody n b | n i y = b i}

/-- A radial piece, retaining the apex even when its base is empty.
T selects the closed or half-open scaling range. -/
def radialPiece (F : Set E) (T : Set ℝ) : Set E :=
  {0} ∪ {x | ∃ t ∈ T, 0 < t ∧ ∃ y ∈ F, t • y = x}

private theorem same_sign_scale_eq (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {i j : I} (hsign : (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0))
    {y z : E} (hy : y ∈ supportFace n b i) (hz : z ∈ supportFace n b j)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t • y = s • z) : t = s := by
  have hi := congrArg (n i) h
  have hj := congrArg (n j) h
  simp only [map_smul,smul_eq_mul,hy.2] at hi
  simp only [map_smul,smul_eq_mul,hz.2] at hj
  have a : t*b i ≤ s*b i := hi ▸ mul_le_mul_of_nonneg_left (hz.1 i) hs.le
  have c : s*b j ≤ t*b j := hj.symm ▸ mul_le_mul_of_nonneg_left (hy.1 j) ht.le
  rcases hsign with hh | hh
  · exact le_antisymm (le_of_mul_le_mul_right a hh.1) (le_of_mul_le_mul_right c hh.2)
  · exact le_antisymm ((mul_le_mul_right_of_neg hh.2).mp c) ((mul_le_mul_right_of_neg hh.1).mp a)

/-- A multiple intersection of same-sign radial pieces is the radial piece
over the intersection of their bases. In the empty-base case it is exactly
the singleton apex, as required by finite inclusion-exclusion. -/
theorem inter_radialPiece_of_same_sign (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (S : Finset I) (hne : S.Nonempty) (T : Set ℝ)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0)) :
    (⋂ i ∈ S, radialPiece (supportFace n b i) T) =
      radialPiece (⋂ i ∈ S, supportFace n b i) T := by
  obtain ⟨i,hi⟩ := hne
  ext x
  simp only [mem_iInter]
  constructor
  · intro hx
    by_cases h0 : x=0
    · exact Or.inl h0
    · obtain ⟨t,ht,htp,y,hy,hxy⟩ := (hx i hi).resolve_left h0
      refine Or.inr ⟨t,ht,htp,y,?_ ,hxy⟩
      simp only [mem_iInter]
      intro j hj
      obtain ⟨r,hr,hrp,z,hz,hxz⟩ := (hx j hj).resolve_left h0
      have eq := same_sign_scale_eq n b (hs i hi j hj) hy hz htp hrp (hxy.trans hxz.symm)
      rw [← eq,← hxy] at hxz
      have he : z = y := by
        have h := congrArg (fun w : E ↦ t⁻¹ • w) hxz
        simpa only [smul_smul,inv_mul_cancel₀ htp.ne',one_smul] using h
      exact he ▸ hz
  · intro hx i hi
    rcases hx with h0 | ⟨t,ht,htp,y,hy,hxy⟩
    · exact Or.inl h0
    · exact Or.inr ⟨t,ht,htp,y,(mem_iInter.mp (mem_iInter.mp hy i) hi),hxy⟩

private theorem far_pyramid_of_feasible [Fintype I] (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    {x : E} (hx : x ≠ 0) {t : ℝ} (ht : 1 ≤ t)
    (htx : t • x ∈ inequalityBody n b) (hout : ∃ i, b i < 0)
    (hbound : ∀ x : E, x ≠ 0 → BddAbove (feasibleRadius (fun i ↦ n i x) b)) :
    x ∈ hiddenPyramids n b := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hf := (radius_iff_smul n b x t).mpr ⟨htpos.le,htx⟩
  obtain ⟨l,u,i,j,hl,hlu,hi,hbi,he,hj,hbj,hje,hint⟩ :=
    feasibleRadius_endpoints (fun i ↦ n i x) b htpos hf hout (hbound x hx)
  have htu : t ≤ u := (show t ∈ Icc l u from hint ▸ hf).2
  have hu : 0 < u := htpos.trans_le htu
  have huP : u • x ∈ inequalityBody n b :=
    ((radius_iff_smul n b x u).mp (hint.symm ▸ (show u ∈ Icc l u from ⟨hlu,le_rfl⟩))).2
  refine ⟨j,hbj,u • x,huP,by simpa [map_smul,smul_eq_mul,mul_comm u] using hje,
    u⁻¹,⟨inv_nonneg.mpr hu.le,(inv_le_one₀ hu).mpr (ht.trans htu)⟩,?_⟩
  rw [smul_smul,inv_mul_cancel₀ hu.ne',one_smul]

theorem visible_subset_hidden [Fintype I] (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hne : (inequalityBody n b).Nonempty) (hout : ∃ i, b i < 0)
    (hbound : ∀ x : E, x ≠ 0 → BddAbove (feasibleRadius (fun i ↦ n i x) b)) :
    visiblePyramids n b ⊆ hiddenPyramids n b := by
  intro x hx
  by_cases hx0 : x=0
  · subst x
    obtain ⟨y,hy⟩ := hne
    obtain ⟨i,hi⟩ := hout
    have hnz : y ≠ 0 := by
      rintro rfl
      exact hi.not_ge (by simpa using hy i)
    obtain ⟨j,hj,z,hz,hzJ,t,ht,hzt⟩ := far_pyramid_of_feasible n b hnz le_rfl
      (by simpa only [one_smul] using hy) ⟨i,hi⟩ hbound
    exact ⟨j,hj,z,hz,hzJ,0,⟨le_rfl,zero_le_one⟩,zero_smul _ _⟩
  · obtain ⟨i,hi,y,hy,hyI,t,ht,rfl⟩ := hx
    have htp : 0 < t := by
      by_contra! h
      exact hx0 (by rw [le_antisymm h ht.1,zero_smul])
    apply far_pyramid_of_feasible n b hx0 ((one_le_inv₀ htp).mpr ht.2.le) _ hout hbound
    rwa [smul_smul,inv_mul_cancel₀ htp.ne',one_smul]

/-- Restricting the signed radial partition to a finite sample gives an
exact subtraction of counts, with every boundary point handled once. -/
theorem signed_radial_count [Fintype I] {A : Type*} (sample : Finset A) (x : A → E)
    (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hne : (inequalityBody n b).Nonempty) (hout : ∃ i, b i < 0)
    (hbound : ∀ x : E, x ≠ 0 → BddAbove (feasibleRadius (fun i ↦ n i x) b)) :
    letI := Classical.decEq A
    letI := Classical.propDecidable
    (sample.filter (fun a ↦ x a ∈ inequalityBody n b)).card +
      (sample.filter (fun a ↦ x a ∈ visiblePyramids n b)).card =
      (sample.filter (fun a ↦ x a ∈ hiddenPyramids n b)).card := by
  classical
  have split := signed_radial_decomposition n b hne hout hbound
  have inc := visible_subset_hidden n b hne hout hbound
  have hd : Disjoint (sample.filter (fun a ↦ x a ∈ inequalityBody n b))
      (sample.filter (fun a ↦ x a ∈ visiblePyramids n b)) := by
    refine Finset.disjoint_left.mpr fun a ha hb ↦ ?_
    have hA := (Finset.mem_filter.mp ha).2
    rw [split] at hA
    exact hA.2 (Finset.mem_filter.mp hb).2
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext a
  simp only [Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (⟨he,h⟩ | ⟨he,h⟩)
    · rw [split] at h
      exact ⟨he,h.1⟩
    · exact ⟨he,inc h⟩
  · rintro ⟨ha,h⟩
    by_cases hv : x a ∈ visiblePyramids n b
    · exact Or.inr ⟨ha,hv⟩
    · exact Or.inl ⟨ha,split.symm ▸ ⟨h,hv⟩⟩

def radialSample {A : Type*} (sample : Finset A) (x : A → E)
    (F : Set E) (T : Set ℝ) : Finset A := by
  classical
  exact sample.filter (fun a ↦ x a ∈ radialPiece F T)

/-- Inclusion-exclusion for a same-sign union of radial pieces, expressed
using actual intersections of their bases. -/
theorem radial_count_inclusion_exclusion {A : Type*} [DecidableEq A] (sample : Finset A) (x : A → E)
    (n : I → E →ₗ[ℝ] ℝ) (b : I → ℝ) (S : Finset I) (T : Set ℝ)
    (hs : ∀ i ∈ S, ∀ j ∈ S, (0 < b i ∧ 0 < b j) ∨ (b i < 0 ∧ b j < 0)) :
    ((S.biUnion (fun i ↦ radialSample sample x (supportFace n b i) T)).card:ℤ) =
      ∑ t : S.powerset.filter (·.Nonempty), (-1:ℤ)^(t.val.card+1) *
        ((radialSample sample x (⋂ i ∈ t.val, supportFace n b i) T).card:ℤ) := by
  rw [Finset.inclusion_exclusion_card_biUnion]
  apply Finset.sum_congr rfl
  intro t _
  have hn := (mem_filter.mp t.property).2
  have ht := mem_powerset.mp (mem_filter.mp t.property).1
  have hh := inter_radialPiece_of_same_sign n b t.val hn T (fun i hi j hj ↦ hs i (ht hi) j (ht hj))
  have eq :
      t.val.inf' hn (fun i ↦ radialSample sample x (supportFace n b i) T) =
        radialSample sample x (⋂ i ∈ t.val, supportFace n b i) T := by
    classical
    ext a
    rw [Finset.mem_inf',radialSample,Finset.mem_filter,← hh]
    simp only [radialSample,Finset.mem_filter,mem_iInter]
    constructor
    · intro h
      obtain ⟨i,hi⟩ := hn
      exact ⟨(h i hi).1,fun j hj ↦ (h j hj).2⟩
    · intro h i hi
      exact ⟨h.1,h.2 i hi⟩
  rw [eq]

#print axioms radial_count_inclusion_exclusion

#print axioms signed_radial_count

#print axioms inter_radialPiece_of_same_sign

#print axioms signed_radial_decomposition
end Geometry

#print axioms feasibleRadius_endpoints
end
end KiwiLean.R001
