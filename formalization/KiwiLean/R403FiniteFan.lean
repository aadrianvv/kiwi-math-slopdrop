import KiwiLean.R403Zonotope
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Topology.Connected.Clopen

/-! # Finite normal fans and lexicographic maximization

The family of all nonempty exposed faces of a polytope is finite.
For a compact body with this property, perturbing a functional by a
small positive multiple of a second functional maximizes the latter
over the first face. We will use the statement also on lower-dimensional
residual bodies, without assuming that those have interior.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403.Zones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K A : Set E} {f g : E →L[ℝ] ℝ}

abbrev face (K : Set E) (f : E →L[ℝ] ℝ) := f.toExposed K

def fan (K : Set E) : Set (Set E) := range (face K)

theorem exposed (K : Set E) (f : E →L[ℝ] ℝ) : IsExposed ℝ K (face K f) :=
  ContinuousLinearMap.toExposed.isExposed

theorem face_nonempty (hc : IsCompact K) (hn : K.Nonempty) (f : E →L[ℝ] ℝ) :
    (face K f).Nonempty := by
  obtain ⟨x,hx,h⟩ := hc.exists_isMaxOn hn f.continuous.continuousOn
  exact ⟨x,hx,fun _ hy => h hy⟩

theorem compact_face (hc : IsCompact K) (f : E →L[ℝ] ℝ) : IsCompact (face K f) :=
  hc.of_isClosed_subset ((exposed K f).isClosed hc.isClosed) (exposed K f).subset

theorem face_zero (K : Set E) : face K 0 = K :=
  Subset.antisymm (exposed K 0).subset fun _ hx => ⟨hx,fun _ _ => le_rfl⟩

theorem face_const {p : E} (hp : p ∈ face K f) {x : E} (hx : x ∈ face K f) :
    f x = f p := (hp.2 _ hx.1).antisymm (hx.2 _ hp.1)

theorem face_of_const (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y) : face K f = K :=
  Subset.antisymm (exposed K f).subset fun y hy => ⟨hy,fun x hx => (h x hx y hy).le⟩

theorem nested_const (K : Set E) (f : E →L[ℝ] ℝ) :
    face (face K f) f = face K f :=
  face_of_const fun _ hx _ hy => face_const hy hx

theorem nested_neg (K : Set E) (f : E →L[ℝ] ℝ) :
    face (face K (-f)) f = face K (-f) :=
  face_of_const fun _ hx _ hy => neg_injective (face_const hy hx)

private theorem face_hull (V : Set E) (f : E →L[ℝ] ℝ) :
    face (convexHull ℝ V) f = convexHull ℝ (V ∩ face (convexHull ℝ V) f) := by
  let F := face (convexHull ℝ V) f
  let L := convexHull ℝ (V ∩ F)
  have he := exposed (convexHull ℝ V) f
  have hc := convex_convexHull ℝ V
  have hh : Convex ℝ {x | x ∈ convexHull ℝ V ∧ (x ∈ F → x ∈ L)} := by
    refine convex_iff_openSegment_subset.mpr fun x hx y hy z hz =>
      ⟨hc.openSegment_subset hx.1 hy.1 hz, fun hz' => ?_⟩
    exact (convex_convexHull ℝ (V ∩ F)).openSegment_subset
      (hx.2 (he.isExtreme.left_mem_of_mem_openSegment hx.1 hy.1 hz' hz))
      (hy.2 (he.isExtreme.right_mem_of_mem_openSegment hx.1 hy.1 hz' hz)) hz
  have hsub : V ⊆ {x | x ∈ convexHull ℝ V ∧ (x ∈ F → x ∈ L)} :=
    fun x hx => ⟨subset_convexHull ℝ _ hx, fun hx' => subset_convexHull ℝ _ ⟨hx,hx'⟩⟩
  exact Subset.antisymm (fun _ hx => (convexHull_min hsub hh hx.1).2 hx)
    (convexHull_min inter_subset_right (he.convex hc))

theorem finite_fan {V : Set E} (hV : V.Finite) (h : convexHull ℝ V = K) :
    (fan K).Finite := by
  subst K
  refine (hV.powerset.image (convexHull ℝ)).subset ?_
  rintro _ ⟨f,rfl⟩
  exact ⟨_, inter_subset_left, (face_hull V f).symm⟩

/-- Sufficiently small perturbations cannot acquire maximizers outside
the original face. -/
theorem nearby (hf : (fan K).Finite) (f g : E →L[ℝ] ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, face K (f + t • g) ⊆ face K f := by
  let : Fintype (fan K) := hf.fintype
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ A : fan K, (A : Set E) = face K (f+t • g) →
      (A : Set E) ⊆ face K f := by
    apply eventually_all.mpr
    rintro ⟨A,a,hA⟩
    subst A
    by_cases h : face K a ⊆ face K f
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    have hex : ¬∀ y ∈ K, f y ≤ f x := fun hy => hx' ⟨hx.1,hy⟩
    push Not at hex
    obtain ⟨y,hy,hxy⟩ := hex
    have he : ∀ᶠ t : ℝ in 𝓝 0, f x + t * g x < f y + t * g y :=
      (isOpen_lt (by fun_prop : Continuous fun t : ℝ => f x + t * g x)
        (by fun_prop : Continuous fun t : ℝ => f y + t * g y)).mem_nhds (by simpa)
    filter_upwards [he] with t ht heq
    have hx'' : x ∈ face K (f+t • g) := heq ▸ hx
    exact (not_le.mpr ht (hx''.2 y hy)).elim
  exact h.mono fun t ht => ht ⟨_, f+t • g, rfl⟩ rfl

theorem lexicographic (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite)
    (f g : E →L[ℝ] ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, face K (f + t • g) = face (face K f) g := by
  filter_upwards [(nearby hf f g).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht ts
  have hpos : 0 < t := ts
  have hsub : face K (f+t • g) ⊆ face (face K f) g := by
    intro x hx
    refine ⟨ht hx,fun y hy => ?_⟩
    have h : f y + t * g y ≤ f x + t * g x := hx.2 _ hy.1
    rw [face_const (ht hx) hy] at h
    exact le_of_mul_le_mul_left (le_of_add_le_add_left h) hpos
  refine Subset.antisymm hsub ?_
  intro x hx
  obtain ⟨p,hp⟩ := face_nonempty hc hn (f+t • g)
  refine ⟨hx.1.1,fun y hy => (hp.2 y hy).trans ?_⟩
  change f p + t * g p ≤ f x + t * g x
  rw [face_const hx.1 (ht hp), face_const hx (hsub hp)]

theorem nested_finite (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite)
    (f : E →L[ℝ] ℝ) : (fan (face K f)).Finite := by
  apply hf.subset
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht⟩ := (lexicographic hc hn hf f g).exists
  exact ⟨_,ht⟩

end KiwiLean.R403.Zones
