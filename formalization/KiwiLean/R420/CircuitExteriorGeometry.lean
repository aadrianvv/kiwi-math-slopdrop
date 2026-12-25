module

public import KiwiLean.R420.CircuitDualRidge
public import KiwiLean.R420.CircuitChamberSwitch
public import KiwiLean.R420.CircuitAffineFaces

/-! # The common exterior geometry, without a ridge-incidence or coverage assumption

Work on a fixed ambient index set, including potentially redundant inequalities.
The two neighbouring simplicial chambers have the same exterior facets.
Every extension of an unchanged exterior ridge belongs to one of its two
old endpoint facets, even in the union of both triangulations. -/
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

@[expose] def basisFace (R : RowFrame H d) (u : V→ℝ) (S : Finset V) : Prop :=
  ∃ F : Bases V d, Feasible u (R.row F u) ∧ S⊆F.val

omit [DecidableEq V] in
theorem node_at_basis (R : RowFrame H d) {u : V→ℝ} (F : Bases V d)
    (ok : Feasible u (R.row F u)) :
    ∃ z : Nodes H u, F.val⊆active u z.val := by
  have sub : F.val⊆active u (R.row F u) := fun j hj => mem_active.mpr (R.on_basis F u j hj)
  exact ⟨⟨R.row F u,ok,fun x y eq => R.determines F x y (fun j hj => eq j (sub hj))⟩,sub⟩

theorem basisFace_iff_presented [Nonempty V] (R : RowFrame H d) (u : V→ℝ)
    (positive : ∀j,0<u j) (center : ∀ h : H, (∀j,h.val j≤0) → h=0)
    (simple : ∀ z : Nodes H u,(active u z.val).card=d) (S : Finset V) :
    basisFace R u S ↔ PresentedFace ((ℝ ∙ u)⊔H) S := by
  rw [affine_faces_by_nodes R positive center simple]
  constructor
  · rintro ⟨F,ok,sub⟩
    obtain ⟨z,up⟩ := node_at_basis R F ok
    exact ⟨z,sub.trans up⟩
  rintro ⟨z,sub⟩
  let F : Bases V d := ⟨active u z.val,simple z⟩
  have eq : R.row F u=z.val := R.determines F _ _ (fun j hj =>
    (R.on_basis F u j hj).trans (mem_active.mp hj).symm)
  exact ⟨F,eq ▸ z.property.1,sub⟩

/-- All feasible nearby bases lift to a wall vertex; conversely every ordinary
wall vertex survives in both neighboring chambers. -/
@[expose] def ExteriorData (R : RowFrame H d) (t : V→ℝ) (s : Nodes H t) (u : V→ℝ) : Prop :=
  (∀ F : Bases V d, Feasible u (R.row F u) →
    ∃ z : Nodes H t,F.val⊆active t z.val) ∧
  ∀ (F : Bases V d) (z : Nodes H t),z≠s → F.val=active t z.val → Feasible u (R.row F u)

theorem eventual_exterior (R : RowFrame H d) (size : C.card=d+1)
    (circ : Wall.NormalizedRelation θ C w c) (sing : N) (tightC : active t sing.val=C)
    (simple : ∀ n : N,n≠sing → (active t n.val).card=d) (b : V→ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, ExteriorData R t sing (t+h • b) := by
  filter_upwards [chamber_at_circuit R size circ sing tightC simple b] with h facets
  constructor
  · intro F feasible
    rcases (facets F).mp feasible with ⟨n,_,e⟩|⟨j,_,e,_⟩
    · exact ⟨n,e ▸ Finset.Subset.rfl⟩
    exact ⟨sing,tightC ▸ e ▸ Finset.erase_subset _ _⟩
  exact fun F z ne eq => (facets F).mpr (.inl ⟨z,ne,eq⟩)

theorem geometric_exterior (R : RowFrame H d) (sing : N) (tightC : active t sing.val=C)
    (simple : ∀ n : N,n≠sing → (active t n.val).card=d)
    {u v : V→ℝ} (left : ExteriorData R t sing u) (right : ExteriorData R t sing v) :
    (∀ x : N,x≠sing → basisFace R u (active t x.val) ∧ basisFace R v (active t x.val)) ∧
    (∀ S : Finset V,S.card=d → (∃ j∈S,j∉C) → (basisFace R u S ∨ basisFace R v S) →
      ∃ x : N,x≠sing ∧ S=active t x.val) ∧
    ∀ x y : N,x≠sing → y≠sing → Adjacent t x y →
      Anchored.RidgeNeighbor (fun S => basisFace R u S ∨ basisFace R v S)
        (active t x.val) (active t y.val) := by
  classical
  have both (x : N) (ne : x≠sing) : basisFace R u (active t x.val) ∧ basisFace R v (active t x.val) := by
    let F : Bases V d := ⟨active t x.val,simple x ne⟩
    exact ⟨⟨F,left.2 F x ne rfl,Finset.Subset.rfl⟩,⟨F,right.2 F x ne rfl,Finset.Subset.rfl⟩⟩
  have lift (S : Finset V) (live : basisFace R u S ∨ basisFace R v S) :
      ∃ z : N,S⊆active t z.val := by
    rcases live with ⟨F,ok,sub⟩|⟨F,ok,sub⟩
    · obtain ⟨z,up⟩ := left.1 F ok
      exact ⟨z,sub.trans up⟩
    obtain ⟨z,up⟩ := right.1 F ok
    exact ⟨z,sub.trans up⟩
  refine ⟨both,?_,?_⟩
  · rintro S size ⟨j,jS,jC⟩ live
    obtain ⟨z,sub⟩ := lift S live
    have ne : z≠sing := fun eq => jC (tightC ▸ eq ▸ sub jS)
    exact ⟨z,ne,Finset.eq_of_subset_of_card_le sub (by rw [simple z ne,size])⟩
  rintro x y _ yn ⟨i,ix,j,jx,fy⟩
  let r := (active t x.val).erase i
  have ir : i∉r := Finset.notMem_erase _ _
  have jr : j∉r := fun e => jx (Finset.mem_of_mem_erase e)
  have ij : i≠j := fun e => jx (e ▸ ix)
  have fx : active t x.val=insert i r := (Finset.insert_erase ix).symm
  have step := ridge_extensions (live:=fun S => basisFace R u S ∨ basisFace R v S) x y ir jr ij fx fy (fun k _ hk => lift _ hk)
    (fy ▸ Or.inl (both y yn).1)
  exact Eq.mp (congrArg₂ (Anchored.RidgeNeighbor _) fx.symm fy.symm) step

#print axioms eventual_exterior
#print axioms geometric_exterior
end KiwiLean.R420.DualPivot
