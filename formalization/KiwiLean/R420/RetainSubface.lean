import KiwiLean.R420.BoundaryTable

/-! Every subset of a retained genuine simple facet is exposed by a
literal small linear displacement of its dual vertex. This recovers
the complete boundary complex from the stable finite facet table. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul Module Matrix Filter Topology Metric
set_option autoImplicit false
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ}

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem rayRead_add (M : Fin d → V → ℝ) (x y : Fin d → ℝ) (v : V) :
    rayRead M (x+y) v = rayRead M x v + rayRead M y v := by
  simp only [rayRead,Pi.add_apply,add_mul,Finset.sum_add_distrib]

omit [Nonempty V] in
theorem subface_exposed (M : Fin d → V → ℝ) (f : Fin d ↪ V)
    (nz : (faceMatrix M f).det ≠ 0)
    (strict : ∀ v ∉ Set.range f, rayRead M (faceRow M f) v < 1)
    (S : Finset V) (sub : ∀ v∈S,v∈Set.range f) :
    ∃ x : Fin d → ℝ, (∀ v, rayRead M x v ≤ 1) ∧
      (∀ v, v∈S ↔ rayRead M x v=1) := by
  classical
  let w (i : Fin d) : ℝ := if f i∈S then 0 else -1
  have sur : Function.Surjective (faceMatrix M f).mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr nz))
  obtain ⟨u,hu⟩ := sur w
  have readU (i : Fin d) : rayRead M u (f i)=w i := by
    have e := congrFun hu i
    change (∑ j, u j * M j (f i))=w i
    change (∑ j, M j (f i) * u j)=w i at e
    simpa only [mul_comm] using e
  have readF (i : Fin d) : rayRead M (faceRow M f) (f i)=1 := faceRow_reads (M:=Matrix.of M) f nz i
  let x (t : ℝ) := faceRow M f+t • u
  have ex (t : ℝ) (v : V) : rayRead M (x t) v = rayRead M (faceRow M f) v+t*rayRead M u v := by
    have sm : rayRead M (t • u) v = t * rayRead M u v := read_smul (Matrix.of M) t u v
    change rayRead M (faceRow M f+t • u) v = _
    rw [rayRead_add,sm]
  have st : ∀ᶠ t : ℝ in 𝓝 0, ∀ v ∉ Set.range f, rayRead M (x t) v<1 := by
    apply eventually_all.mpr
    intro v
    by_cases h : v∈Set.range f
    · exact .of_forall fun _ h' => (h' h).elim
    have cont : Continuous (fun t : ℝ => rayRead M (x t) v) := by
      simp only [ex]
      exact continuous_const.add (continuous_id.mul continuous_const)
    have base : rayRead M (x 0) v < 1 := by simpa only [ex,zero_mul,add_zero] using strict v h
    filter_upwards [cont.continuousAt.eventually_lt_const base] with t ht _ using ht
  obtain ⟨δ,pδ,small⟩ := Metric.mem_nhds_iff.mp st
  let t:=δ/2
  have pos : 0<t := by dsimp [t]; linarith
  have tm : t ∈ ball (0:ℝ) δ := by rw [mem_ball,dist_zero_right,Real.norm_of_nonneg pos.le]; dsimp [t]; linarith
  have out := small tm
  refine ⟨x t,fun v=>?_,fun v=>?_⟩
  · by_cases hv : v∈Set.range f
    · obtain ⟨i,rfl⟩ := hv
      rw [ex,readF,readU]
      by_cases h : f i∈S <;> simp [w,h,pos.le]
    exact (out v hv).le
  · by_cases hv : v∈Set.range f
    · obtain ⟨i,rfl⟩ := hv
      rw [ex,readF,readU]
      by_cases h : f i∈S
      · simp [w,h]
      · simp [w,h,pos.ne']
    have n : v∉S := fun hvS=>hv (sub v hvS)
    exact ⟨fun h=>(n h).elim,fun h=>False.elim ((out v hv).ne h)⟩

/-- All faces of the original complex are exactly the exposed faces
for any sufficiently small perturbation of its rays. -/
theorem boundary_table_open (Δ : Complex V) (M : Fin d → V → ℝ)
    (center : Centered M)
    (rank : finrank ℝ (Submodule.span ℝ (Set.range M))=d)
    (boundary : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 M))))
    (interp : Interpolates Δ M) (cover : ∀ S, Δ.face S → ∃ F, S⊆F ∧ Δ.face F ∧ F.card=d) :
    ∀ᶠ N in 𝓝 M, Centered N ∧ Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 N))) := by
  classical
  have dim (S) (hs : Δ.face S) : S.card ≤ d := by
    obtain ⟨F,sub,_,c⟩ := cover S hs
    exact (Finset.card_le_card sub).trans c.le
  have simple := boundary_simple_basis Δ M center boundary interp dim
  have good := sphere_positive_of_center_rank M rank center
  filter_upwards [centered_rank_open M rank center,table_open M good simple,no_new_sets_open M good] with N hn hT noNew
  refine ⟨hn.2,fun S=>?_⟩
  change Δ.face S ↔ DualPivot.PresentedFace _ S
  rw [exact_tight_iff Δ N hn.2 S]
  constructor
  · intro hs
    obtain ⟨F,sub,hF,card⟩ := cover S hs
    let e : ↥F ≃ Fin d := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card])
    let f : Fin d ↪ V := ⟨fun i => (e.symm i).val,Subtype.val_injective.comp e.symm.injective⟩
    have range (v : V) : v∈F ↔ v∈Set.range f := by
      refine ⟨fun hv => ⟨e ⟨v,hv⟩,?_⟩,?_⟩
      · simp [f]
      · rintro ⟨i,rfl⟩; exact (e.symm i).property
    obtain ⟨x,hx,he⟩ := (feasible_face Δ M center boundary F).mpr hF
    have old : feasibleBasis M f := ⟨x,hx,fun i=>he _ (e.symm i).property⟩
    obtain ⟨nz,strict⟩ := hT.2 f ((hT.1 f).mpr old)
    exact subface_exposed N f nz strict S (fun v hv=>(range v).mp (sub hv))
  · rintro ⟨x,hx,he⟩
    exact (feasible_face Δ M center boundary S).mp (noNew S ⟨x,hx,fun v hv=>(he v).mp hv⟩)

#print axioms boundary_table_open
end KiwiLean.R420.Wall
