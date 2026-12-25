module

public import KiwiLean.R420.CircuitWallFeasibility
public import KiwiLean.R420.CircuitWeights

/-! # The actual neighboring feasible simplices of a simple circuit wall

The only exceptional vertex is given by its tight set C. There is no
assumption that a subdivision flips. Testing the affine interpolation
inequalities proves that the unchanged simple vertices persist and
each C-minus-one simplex is selected exactly by the sign of the
circuit slack at its missing vertex. -/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {θ : Fin d → V→ℝ}
    {C : Finset V} {c t b : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

omit [Fintype V] in
theorem RowFrame.circuit_delete (R : RowFrame H d) (size : C.card=d+1) :
    Wall.DeleteFit θ C := by
  intro j jC b
  let F : Bases V d := ⟨C.erase j,by have := Finset.card_erase_add_one jC; omega⟩
  exact ⟨(R.row F b).val,(R.row F b).property,
     fun k kC ne => R.on_basis F b k (Finset.mem_erase.mpr ⟨ne,kC⟩)⟩

omit [Fintype V] in
theorem omit_one {C F : Finset V} (sub : F⊆C) (size : C.card=F.card+1) :
    ∃ j∈C, F=C.erase j := by
  have proper : F⊂C := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨sub,?_⟩
    rintro rfl
    omega
  obtain ⟨j,jC,nj⟩ := Finset.ssubset_iff_of_subset sub |>.mp proper
  refine ⟨j,jC,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro k kF
    exact Finset.mem_erase.mpr ⟨fun e => nj (e ▸ kF),sub kF⟩
  have := Finset.card_erase_add_one jC
  omega

/-- For either sign of s, this gives every feasible d-basis, not just
a necessary constraint on the circuit facets. -/
theorem chamber_at_circuit (R : RowFrame H d) (size : C.card=d+1)
    (circ : Wall.NormalizedRelation θ C w c)
    (sing : N) (tightC : active t sing.val=C)
    (simple : ∀ n : N, n≠sing → (active t n.val).card=d) (b : V→ℝ) :
    ∀ᶠ s : ℝ in 𝓝 0, ∀ F : Bases V d,
      Feasible (t+s • b) (R.row F (t+s • b)) ↔
      (∃ n : N, n≠sing ∧ F.val=active t n.val) ∨
      ∃ j∈C, F.val=C.erase j ∧ 0≤s * (Wall.value c b / c j) := by
  classical
  have exactC := Wall.support_exact circ (R.circuit_delete size)
  have cut (F : Bases V d) (sub : F.val⊆C) : R.row F t=sing.val := by
    apply R.determines F
    intro k kF
    rw [R.on_basis F t k kF]
    exact (mem_active.mp (tightC ▸ sub kF)).symm
  have noSlope (F : Bases V d) (k : V) (kF : k∈F.val) : slack R F b k=0 :=
    sub_eq_zero.mpr (R.on_basis F b k kF).symm
  have omitSlope (F : Bases V d) (j : V) (jC : j∈C) (e : F.val=C.erase j) :
      slack R F b j = Wall.value c b / c j := by
    apply (eq_div_iff ((exactC j).mpr jC)).mpr
    exact (Wall.residue_at circ b j (R.row F b).property
      (fun k kC ne => R.on_basis F b k (e ▸ Finset.mem_erase.mpr ⟨ne,kC⟩))).symm
  filter_upwards [stable_bases R t b] with s test
  intro F
  rw [test]
  constructor
  · rintro ⟨feas,dirs⟩
    have sub : F.val⊆active t (R.row F t) := fun j hl => mem_active.mpr (R.on_basis F t j hl)
    let n : N := ⟨R.row F t,feas,fun x y eq => R.determines F x y (fun j hj => eq j (sub hj))⟩
    by_cases same : n=sing
    · have act : active t (R.row F t)=C := by change active t n.val=C; rw [same,tightC]
      obtain ⟨j,jC,e⟩ := omit_one (act ▸ sub) (by rw [size,F.property])
      exact .inr ⟨j,jC,e,omitSlope F j jC e ▸ dirs j (act ▸ jC)⟩
    exact .inl ⟨n,same,Finset.eq_of_subset_of_card_le sub (by rw [simple n same,F.property])⟩
  rintro (⟨n,_,e⟩|⟨j,jC,e,dir⟩)
  · have eq : R.row F t=n.val := by
      apply R.determines F
      intro k kF
      exact (R.on_basis F t k kF).trans (mem_active.mp (e ▸ kF)).symm
    refine ⟨eq ▸ n.property.1,fun k hk => ?_⟩
    rw [noSlope F k (e ▸ eq ▸ hk),mul_zero]
  have sub : F.val⊆C := e ▸ Finset.erase_subset _ _
  have eq := cut F sub
  refine ⟨eq ▸ sing.property.1,fun k hk => ?_⟩
  by_cases same : k=j
  · simpa only [same,omitSlope F j jC e] using dir
  have kC : k∈C := tightC ▸ eq ▸ hk
  rw [noSlope F k (e ▸ Finset.mem_erase.mpr ⟨same,kC⟩),mul_zero]

#print axioms chamber_at_circuit
end KiwiLean.R420.DualPivot
