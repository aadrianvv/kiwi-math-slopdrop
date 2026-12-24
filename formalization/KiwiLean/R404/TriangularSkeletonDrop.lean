import KiwiLean.R404.TriangularCylinderCalculus

/-! R404 §8, (16)–(17): removing a bounded number of open and
closed tests costs only their probabilities, not the probability of
the whole exterior skeleton. The actual site law is used throughout. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal Classical Topology ProbabilityTheory

namespace KiwiLean.R404.Triangular

structure SupportedColorTest where
  sites : Finset Site
  event : Set Config
  reads : EventReads sites event

namespace SupportedColorTest

def allOf {ι : Type*} (A : ι → SupportedColorTest) (s : Finset ι) : SupportedColorTest where
  sites := s.biUnion fun i => (A i).sites
  event := ⋂ i ∈ s, (A i).event
  reads := by
    intro x y he
    apply propext
    simp only [mem_iInter]
    exact ⟨fun h i hi => (Iff.of_eq ((A i).reads (he.mono (by
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)))).mp (h i hi),
      fun h i hi => (Iff.of_eq ((A i).reads (he.mono (by
        intro z hz
        exact Finset.mem_biUnion.mpr ⟨i,hi,hz⟩)))).mpr (h i hi)⟩

def inter (A B : SupportedColorTest) : SupportedColorTest :=
  ⟨A.sites ∪ B.sites,A.event ∩ B.event,A.reads.inter B.reads⟩

theorem allOf_increasing {ι : Type*} {A : ι → SupportedColorTest} (s : Finset ι)
    (h : ∀ i, IncreasingColors (A i).event) :
    IncreasingColors (allOf A s).event := by
  intro x y hY he
  change x ∈ ⋂ i ∈ s, (A i).event
  exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => h i (mem_iInter.mp (mem_iInter.mp hY i) hi) he

theorem allOf_decreasing {ι : Type*} {A : ι → SupportedColorTest} (s : Finset ι)
    (h : ∀ i, DownwardColors (A i).event) :
    DownwardColors (allOf A s).event := by
  intro x y hX he
  change y ∈ ⋂ i ∈ s, (A i).event
  exact mem_iInter.mpr fun i => mem_iInter.mpr fun hi => h i (mem_iInter.mp (mem_iInter.mp hX i) hi) he

theorem allOf_union_event {ι : Type*} (A : ι → SupportedColorTest) (s t : Finset ι) :
    (allOf A (s ∪ t)).event = (allOf A s).event ∩ (allOf A t).event := by
  ext ω
  simp [allOf,or_imp,forall_and]

theorem allOf_insert_event {ι : Type*} (A : ι → SupportedColorTest) (s : Finset ι) (i : ι) :
    (allOf A (insert i s)).event = (A i).event ∩ (allOf A s).event := by
  ext ω
  simp [allOf]

theorem allOf_diff_event {ι : Type*} (A : ι → SupportedColorTest) {s t : Finset ι} (h : s ⊆ t) :
    (allOf A t).event = (allOf A s).event ∩ (allOf A (t \ s)).event := by
  have E : s ∪ (t \ s) = t := by
    ext x
    by_cases H : x ∈ s
    · simp [H,h H]
    · simp [H]
  exact (congrArg (fun u => (allOf A u).event) E.symm).trans (allOf_union_event A s (t \ s))

theorem allOf_probability_ge_prod_increasing (p : Set.Icc (0:ℝ) 1) {ι : Type*}
    (A : ι → SupportedColorTest) (h : ∀ i, IncreasingColors (A i).event) (s : Finset ι) :
    (∏ i ∈ s, (siteLaw p).real (A i).event) ≤ (siteLaw p).real (allOf A s).event := by
  induction s using Finset.induction_on with
  | empty => simp [allOf,probReal_univ]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,allOf_insert_event]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
      (siteLaw_harris_increasing p (A i).reads (allOf A s).reads (h i) (allOf_increasing s h))

theorem allOf_probability_ge_prod_decreasing (p : Set.Icc (0:ℝ) 1) {ι : Type*}
    (A : ι → SupportedColorTest) (h : ∀ i, DownwardColors (A i).event) (s : Finset ι) :
    (∏ i ∈ s, (siteLaw p).real (A i).event) ≤ (siteLaw p).real (allOf A s).event := by
  induction s using Finset.induction_on with
  | empty => simp [allOf,probReal_univ]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,allOf_insert_event]
    exact (mul_le_mul_of_nonneg_left ih measureReal_nonneg).trans
      (siteLaw_harris_decreasing p (A i).reads (allOf A s).reads (h i) (allOf_decreasing s h))

end SupportedColorTest

structure PatchSkeleton (ι κ : Type*) where
  rootJoin : SupportedColorTest
  opened : ι → SupportedColorTest
  closed : κ → SupportedColorTest
  incRoot : IncreasingColors rootJoin.event
  incOpen : ∀ i, IncreasingColors (opened i).event
  decClosed : ∀ j, DownwardColors (closed j).event
  colorsSeparateRoot : ∀ j, Disjoint rootJoin.sites (closed j).sites
  colorsSeparate : ∀ i j, Disjoint (opened i).sites (closed j).sites

namespace PatchSkeleton

variable {ι κ : Type*} (D : PatchSkeleton ι κ)

def retained (F : Finset ι) (G : Finset κ) : SupportedColorTest :=
  (SupportedColorTest.allOf D.opened F).inter (SupportedColorTest.allOf D.closed G)

def skeleton (F : Finset ι) (G : Finset κ) : SupportedColorTest :=
  (D.rootJoin.inter (SupportedColorTest.allOf D.opened F)).inter (SupportedColorTest.allOf D.closed G)

private theorem ordinary_colors_separate (F : Finset ι) (G : Finset κ) :
    Disjoint (SupportedColorTest.allOf D.opened F).sites (SupportedColorTest.allOf D.closed G).sites := by
  apply Finset.disjoint_left.mpr
  intro z h₁ h₂
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h₁
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h₂
  exact Finset.disjoint_left.mp (D.colorsSeparate i j) hi hj

private theorem colors_with_root_separate (F : Finset ι) (G : Finset κ) :
    Disjoint (D.rootJoin.inter (SupportedColorTest.allOf D.opened F)).sites
      (SupportedColorTest.allOf D.closed G).sites := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp (D.colorsSeparateRoot j) hx hj
  · exact Finset.disjoint_left.mp (D.ordinary_colors_separate F G) hx hy

theorem retained_probability (p : Set.Icc (0:ℝ) 1) (F : Finset ι) (G : Finset κ) :
    (siteLaw p).real (D.retained F G).event =
      (siteLaw p).real (SupportedColorTest.allOf D.opened F).event *
        (siteLaw p).real (SupportedColorTest.allOf D.closed G).event :=
  siteLaw_multiply_of_disjoint_events p (D.ordinary_colors_separate F G)
    (SupportedColorTest.allOf D.opened F).reads (SupportedColorTest.allOf D.closed G).reads

theorem skeleton_probability (p : Set.Icc (0:ℝ) 1) (F : Finset ι) (G : Finset κ) :
    (siteLaw p).real (D.skeleton F G).event =
      (siteLaw p).real (D.rootJoin.inter (SupportedColorTest.allOf D.opened F)).event *
        (siteLaw p).real (SupportedColorTest.allOf D.closed G).event :=
  siteLaw_multiply_of_disjoint_events p (D.colors_with_root_separate F G)
    (D.rootJoin.inter (SupportedColorTest.allOf D.opened F)).reads
    (SupportedColorTest.allOf D.closed G).reads

theorem retained_event_of_skeleton {F F' : Finset ι} {G G' : Finset κ}
    (hF : F' ⊆ F) (hG : G' ⊆ G) :
    (D.skeleton F G).event ⊆ (D.retained F' G').event := by
  intro ω h
  exact ⟨mem_iInter.mpr fun i => mem_iInter.mpr fun hi =>
    mem_iInter.mp (mem_iInter.mp h.1.2 i) (hF hi),
    mem_iInter.mpr fun j => mem_iInter.mpr fun hj =>
    mem_iInter.mp (mem_iInter.mp h.2 j) (hG hj)⟩

theorem skeleton_probability_ge_retained_times_dropped (p : Set.Icc (0:ℝ) 1)
    {F F' : Finset ι} {G G' : Finset κ} (hF : F' ⊆ F) (hG : G' ⊆ G) :
    (siteLaw p).real D.rootJoin.event *
        ((∏ i ∈ F \ F', (siteLaw p).real (D.opened i).event) *
          (∏ j ∈ G \ G', (siteLaw p).real (D.closed j).event)) *
        (siteLaw p).real (D.retained F' G').event ≤
      (siteLaw p).real (D.skeleton F G).event := by
  let μ := siteLaw p
  let O := ∏ i ∈ F \ F', μ.real (D.opened i).event
  let C := ∏ j ∈ G \ G', μ.real (D.closed j).event
  let R := μ.real D.rootJoin.event
  let L := μ.real (SupportedColorTest.allOf D.opened F').event
  let U := μ.real (SupportedColorTest.allOf D.closed G').event
  have hO : 0 ≤ O := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have hC : 0 ≤ C := Finset.prod_nonneg fun _ _ => measureReal_nonneg
  have ho : L*O ≤ μ.real (SupportedColorTest.allOf D.opened F).event := by
    have H := siteLaw_harris_increasing p (SupportedColorTest.allOf D.opened F').reads
      (SupportedColorTest.allOf D.opened (F \ F')).reads
      (SupportedColorTest.allOf_increasing F' D.incOpen)
      (SupportedColorTest.allOf_increasing (F \ F') D.incOpen)
    rw [← SupportedColorTest.allOf_diff_event D.opened hF] at H
    exact (mul_le_mul_of_nonneg_left
      (SupportedColorTest.allOf_probability_ge_prod_increasing p D.opened D.incOpen (F \ F'))
      measureReal_nonneg).trans H
  have hj : R*(L*O) ≤ μ.real (D.rootJoin.inter (SupportedColorTest.allOf D.opened F)).event :=
    (mul_le_mul_of_nonneg_left ho measureReal_nonneg).trans
      (siteLaw_harris_increasing p D.rootJoin.reads (SupportedColorTest.allOf D.opened F).reads D.incRoot
        (SupportedColorTest.allOf_increasing F D.incOpen))
  have hc : U*C ≤ μ.real (SupportedColorTest.allOf D.closed G).event := by
    have H := siteLaw_harris_decreasing p (SupportedColorTest.allOf D.closed G').reads
      (SupportedColorTest.allOf D.closed (G \ G')).reads
      (SupportedColorTest.allOf_decreasing G' D.decClosed)
      (SupportedColorTest.allOf_decreasing (G \ G') D.decClosed)
    rw [← SupportedColorTest.allOf_diff_event D.closed hG] at H
    exact (mul_le_mul_of_nonneg_left
      (SupportedColorTest.allOf_probability_ge_prod_decreasing p D.closed D.decClosed (G \ G'))
      measureReal_nonneg).trans H
  rw [D.retained_probability,D.skeleton_probability]
  calc
    _ = (R*(L*O))*(U*C) := by change R*(O*C)*(L*U) = _; ring
    _ ≤ _ := mul_le_mul hj hc (mul_nonneg measureReal_nonneg hC) measureReal_nonneg

theorem skeleton_probability_ge_few_dropped (p : Set.Icc (0:ℝ) 1)
    {F F' : Finset ι} {G G' : Finset κ} (hF : F' ⊆ F) (hG : G' ⊆ G)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {d : ℕ}
    (hd : (F \ F').card+(G \ G').card ≤ d)
    (ho : ∀ i ∈ F \ F', q ≤ (siteLaw p).real (D.opened i).event)
    (hc : ∀ j ∈ G \ G', q ≤ (siteLaw p).real (D.closed j).event) :
    (siteLaw p).real D.rootJoin.event * q^d * (siteLaw p).real (D.retained F' G').event ≤
      (siteLaw p).real (D.skeleton F G).event := by
  have H :=
    D.skeleton_probability_ge_retained_times_dropped p hF hG
  have H₁ : q^(F \ F').card ≤ ∏ i ∈ F \ F', (siteLaw p).real (D.opened i).event := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod₀
      (f := fun _ => q) (fun _ _ => hq) ho
  have H₂ : q^(G \ G').card ≤ ∏ j ∈ G \ G', (siteLaw p).real (D.closed j).event := by
    simpa only [Finset.prod_const] using Finset.prod_le_prod₀
      (f := fun _ => q) (fun _ _ => hq) hc
  have H₃ : q^d ≤ q^((F \ F').card+(G \ G').card) := pow_le_pow_of_le_one hq hq' hd
  rw [pow_add] at H₃
  refine le_trans ?_ H
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H₃.trans (mul_le_mul H₁ H₂ (pow_nonneg hq _) (by positivity)))
      measureReal_nonneg) measureReal_nonneg

end PatchSkeleton

#print axioms PatchSkeleton.skeleton_probability_ge_few_dropped

end KiwiLean.R404.Triangular

