import KiwiLean.R420.DualFacetStability
import KiwiLean.R420.CenteredDual
import KiwiLean.R420.FullSparkPerturbation

/-! The exact finite d-contact table of a simple, bounded dual polytope
is locally constant even at nongeneric ray matrices. A fixed arbitrarily
small Vandermonde perturbation both preserves this genuine facet table
and becomes full spark. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Metric Filter Topology Matrix Set Module
set_option autoImplicit false
variable {V : Type*} [Fintype V] {d : ℕ}

def feasibleSet (M : Matrix (Fin d) V ℝ) (S : Finset V) : Prop :=
  ∃ x : Fin d → ℝ, (∀ v, rayRead M x v ≤ 1) ∧ (∀ v∈S, rayRead M x v=1)

/-- Simultaneous exclusion of all old nonfaces, of every cardinality. -/
theorem no_new_sets_open (M : Matrix (Fin d) V ℝ)
    (center : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0<rayRead M x v) :
    ∀ᶠ N in 𝓝 M, ∀ S : Finset V, feasibleSet N S → feasibleSet M S := by
  classical
  apply eventually_all.mpr
  intro S
  by_cases h : feasibleSet M S
  · exact .of_forall fun _ _=>h
  have bad : ∀ x : Fin d → ℝ, ¬ ((∀ v, rayRead M x v ≤ 1) ∧
          ∀ v ∈ S, rayRead M x v = 1) := fun x hx => h ⟨x,hx⟩
  filter_upwards [no_new_tight_set M center S bad] with N hn
  rintro ⟨x,hx⟩
  exact (hn x hx).elim

def feasibleBasis (M : Matrix (Fin d) V ℝ) (f : Fin d ↪ V) : Prop :=
  ∃ x : Fin d → ℝ, (∀ v, rayRead M x v ≤ 1) ∧ (∀ i, rayRead M x (f i)=1)

def simpleBasisTable (M : Matrix (Fin d) V ℝ) : Prop :=
  ∀ f : Fin d ↪ V, feasibleBasis M f →
    (faceMatrix M f).det ≠ 0 ∧ (∀ v ∉ Set.range f, rayRead M (faceRow M f) v < 1)

theorem table_open (M : Matrix (Fin d) V ℝ)
    (center : ∀ x ∈ sphere (0 : Fin d → ℝ) 1, ∃ v, 0<rayRead M x v)
    (simplicity : simpleBasisTable M) :
    ∀ᶠ N in 𝓝 M, (∀ f, feasibleBasis N f ↔ feasibleBasis M f) ∧
      simpleBasisTable N := by
  classical
  let _ : Fintype (Fin d ↪ V) := Fintype.ofFinite _
  have each (f : Fin d ↪ V) : ∀ᶠ N in 𝓝 M,
      (feasibleBasis N f ↔ feasibleBasis M f) ∧
      (feasibleBasis N f → (faceMatrix N f).det ≠ 0 ∧
        ∀ v ∉ Set.range f, rayRead N (faceRow N f) v < 1) := by
    by_cases h : feasibleBasis M f
    · obtain ⟨nz,strict⟩ := simplicity f h
      filter_upwards [exact_facet_retained M f nz strict] with N hn
      have hh : feasibleBasis N f := by
        refine ⟨faceRow N f,fun v => ?_,hn.2.1⟩
        by_cases hv : v ∈ Set.range f
        · obtain ⟨i,rfl⟩ := hv
          rw [hn.2.1 i]
        exact (hn.2.2 v hv).le
      exact ⟨⟨fun _=>h,fun _=>hh⟩,fun _=>⟨hn.1,hn.2.2⟩⟩
    · let S : Finset V := Finset.univ.image f
      have eq : ∀ v : V, v ∈ S ↔ v ∈ Set.range f := by
        intro v
        simp [S]
      have bad : ∀ x : Fin d → ℝ, ¬ ((∀ v, rayRead M x v ≤ 1) ∧
          ∀ v ∈ S, rayRead M x v = 1) := by
        intro x hx
        exact h ⟨x,hx.1,fun i => hx.2 _ ((eq _).mpr ⟨i,rfl⟩)⟩
      filter_upwards [no_new_tight_set M center S bad] with N hN
      have b : ¬ feasibleBasis N f := by
        rintro ⟨x,hx,he⟩
        apply hN x
        refine ⟨hx,fun v hv => ?_⟩
        obtain ⟨i,rfl⟩ := (eq _).mp hv
        exact he i
      exact ⟨⟨fun g=>(b g).elim,fun g=>(h g).elim⟩,fun g=>(b g).elim⟩
  filter_upwards [eventually_all.mpr each] with N hN using
    ⟨fun f=>(hN f).1,fun f=>(hN f).2⟩

theorem generic_table_approximation (M : Matrix (Fin d) V ℝ)
    (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d)
    (center : ∀ b ∈ Submodule.span ℝ (Set.range M), (∀ v,0≤b v) → b=0)
    (simplicity : simpleBasisTable M) (U : Set (Matrix (Fin d) V ℝ)) (openU : U ∈ 𝓝 M) :
    ∃ N : Matrix (Fin d) V ℝ, N∈U ∧
      (∀ f : Fin d ↪ V, (faceMatrix N f).det ≠ 0) ∧
      (∀ f, feasibleBasis N f ↔ feasibleBasis M f) ∧ simpleBasisTable N ∧
      finrank ℝ (Submodule.span ℝ (Set.range N))=d ∧
      (∀ b ∈ Submodule.span ℝ (Set.range N), (∀ v,0≤b v) → b=0) := by
  have ht := table_open M (sphere_positive_of_center_rank M rank center) simplicity
  have hc := centered_rank_open M rank center
  have h : ∀ᶠ N in 𝓝 M, N∈U ∧
      (∀ f, feasibleBasis N f ↔ feasibleBasis M f) ∧ simpleBasisTable N ∧
      finrank ℝ (Submodule.span ℝ (Set.range N))=d ∧
      (∀ b ∈ Submodule.span ℝ (Set.range N), (∀ v,0≤b v) → b=0) := by
    filter_upwards [openU,ht,hc] with N hu ht hc using ⟨hu,ht.1,ht.2,hc⟩
  let W : Set (Matrix (Fin d) V ℝ) := {N | N∈U ∧
      (∀ f, feasibleBasis N f ↔ feasibleBasis M f) ∧ simpleBasisTable N ∧
      finrank ℝ (Submodule.span ℝ (Set.range N))=d ∧
      (∀ b ∈ Submodule.span ℝ (Set.range N), (∀ v,0≤b v) → b=0)}
  have hw : W ∈ 𝓝 M := h
  let g (t : ℝ) : Matrix (Fin d) V ℝ := t • sparkDirection + M
  have c : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  have eq : g 0=M := by simp [g]
  have hh : g ⁻¹' W ∈ 𝓝 0 := by
    have h' : W ∈ 𝓝 (g 0) := eq.symm ▸ hw
    exact c.continuousAt h'
  obtain ⟨ε,pe,sub⟩ := Metric.mem_nhds_iff.mp hh
  obtain ⟨t,pt,lt,full⟩ := full_spark_perturbation M pe
  have tm : t ∈ ball (0:ℝ) ε := by
    rw [mem_ball,dist_zero_right,Real.norm_of_nonneg pt.le]
    exact lt
  have q : g t ∈ W := sub tm
  refine ⟨t • sparkDirection + M,q.1,fun f=>?_,q.2⟩
  rw [faceMatrix,det_transpose]
  exact full f

#print axioms generic_table_approximation
end KiwiLean.R420.Wall
