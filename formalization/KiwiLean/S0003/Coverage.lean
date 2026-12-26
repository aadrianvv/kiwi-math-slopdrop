import KiwiLean.S0003.Survey

/-! Continuum coverage from two finite meshes at each resolution.
Closed and strict coverage use exactly the same sandwich. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {M Ω α ι : Type*} [PseudoMetricSpace M]

def vacancy (X : Ω → ℝ → M) (t r : ℝ) (z : M) : Set Ω :=
  {ω | ¬ ∃ s ∈ Icc (0:ℝ) t, dist z (X ω s) ≤ r}

def covered (X : Ω → ℝ → M) (t r : ℝ) (strict : Bool) : Set Ω :=
  {ω | ∀ z : M, ∃ s ∈ Icc (0:ℝ) t,
    if strict then dist z (X ω s) < r else dist z (X ω s) ≤ r}

lemma covered_upper (X : Ω → ℝ → M) (t r : ℝ) (strict : Bool) (s : Finset α) (z : α → M) :
    covered X t r strict ⊆ noneHit (fun i => vacancy X t r (z i)) s := by
  intro ω h i _ g
  obtain ⟨a,u,b⟩ := h (z i)
  apply g
  exact ⟨a,u,by split at b;exact b.le;exact b⟩

lemma covered_lower (X : Ω → ℝ → M) (t r ρ : ℝ) (strict : Bool) (s : Finset α) (z : α → M)
    (net : ∀ y : M, ∃ i ∈ s, dist y (z i)+ρ < r) :
    noneHit (fun i => vacancy X t ρ (z i)) s ⊆ covered X t r strict := by
  intro ω h y
  obtain ⟨i,u,b⟩ := net y
  obtain ⟨a,e,g⟩ : ∃ a ∈ Icc (0:ℝ) t, dist (z i) (X ω a) ≤ ρ := not_not.mp (h i u)
  have K : dist y (X ω a) < r := by linarith [dist_triangle y (z i) (X ω a)]
  exact ⟨a,e,by split;exact K;exact K.le⟩

lemma sandwich_limit {l : Filter ι} {f : ι → ℝ} {a b : ℝ → ℝ} {v : ℝ}
    (la : Tendsto a (𝓝[>] 0) (𝓝 v)) (lb : Tendsto b (𝓝[>] 0) (𝓝 v))
    (mesh : ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ g h : ι → ℝ, Tendsto g l (𝓝 (a c)) ∧
      Tendsto h l (𝓝 (b c)) ∧ ∀ᶠ i in l, g i ≤ f i ∧ f i ≤ h i) :
    Tendsto f l (𝓝 v) := by
  apply tendsto_order.mpr
  constructor
  · intro y p
    obtain ⟨c,⟨g,h,u,_,m⟩,q⟩ := (mesh.and (la.eventually (lt_mem_nhds p))).exists
    filter_upwards [m,u.eventually (lt_mem_nhds q)] with i hi k
    exact k.trans_le hi.1
  intro y p
  obtain ⟨c,⟨g,h,_,u,m⟩,q⟩ := (mesh.and (lb.eventually (gt_mem_nhds p))).exists
  filter_upwards [m,u.eventually (gt_mem_nhds q)] with i hi k
  exact hi.2.trans_lt k

variable [LinearOrder α] [MeasurableSpace Ω]

/-- Each fixed resolution has a sparse vacancy law at the given
radius and at a slightly smaller radius. The smaller radius includes
the covering error of the mesh. -/
structure Tested (α : Type*) [LinearOrder α]
    (P : ι → Measure Ω) (X : ι → Ω → ℝ → M) (t r : ι → ℝ)
    (l : Filter ι) (u : ℝ) : Prop where
  limits : ∃ a b : ℝ → ℝ, Tendsto a (𝓝[>] 0) (𝓝 u) ∧ Tendsto b (𝓝[>] 0) (𝓝 u) ∧
    ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ (G : ι → Mesh α) (z : ι → α → M) (ρ : ι → ℝ),
      (∀ᶠ i in l, ∀ y : M, ∃ j ∈ (G i).sites, dist y (z i j) + ρ i < r i) ∧
      Surveyed P G (fun i j => vacancy (X i) (t i) (ρ i) (z i j)) l (a c) ∧
      Surveyed P G (fun i j => vacancy (X i) (t i) (r i) (z i j)) l (b c)

theorem Tested.limit {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
    {X : ι → Ω → ℝ → M} {t r : ι → ℝ} {l : Filter ι} {u : ℝ}
    (h : Tested α P X t r l u) (strict : Bool) :
    Tendsto (fun i => (P i).real (covered (X i) (t i) (r i) strict)) l (𝓝 (exp (-u))) := by
  obtain ⟨a,b,la,lb,d⟩ := h.limits
  apply sandwich_limit ((Real.continuous_exp.tendsto _).comp la.neg)
    ((Real.continuous_exp.tendsto _).comp lb.neg)
  filter_upwards [d] with c hc
  obtain ⟨G,z,ρ,v,A,B⟩ := hc
  refine ⟨_,_,A.no_vacancy,B.no_vacancy,?_⟩
  filter_upwards [v] with i hi
  exact ⟨measureReal_mono (covered_lower _ _ _ _ _ _ _ hi),
    measureReal_mono (covered_upper _ _ _ _ _ _)⟩

end KiwiLean.S0003
