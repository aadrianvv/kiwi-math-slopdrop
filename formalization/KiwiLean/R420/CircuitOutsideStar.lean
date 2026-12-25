module

public import KiwiLean.R420.CircuitExteriorGeometry

/-! # The entire local star is unchanged at an outside vertex

Every face containing a fixed outside ray is realized by a tight set of a
feasible row on the wall itself, not just a limit in a nearby chamber.
In particular the dual wall facet has a relative-interior point tight
at that ray alone, giving the peak actual vertex-figure substitution needs.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {u t : V→ℝ} {v : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

theorem outside_star (R : RowFrame H d) (center : ∀ h : H,(∀j,h.val j≤0) → h=0)
    (sing : N) (tightC : active t sing.val=C)
    (simple : ∀ n : N,n≠sing → (active t n.val).card=d)
    (near : ExteriorData R t sing u) (outside : v∉C) (S : Finset V) (vS : v∈S) :
    basisFace R u S ↔ ∃ z : H, Feasible t z ∧ active t z=S := by
  classical
  have off (z : N) (sub : S⊆active t z.val) : z≠sing := fun eq => outside (tightC ▸ eq ▸ sub vS)
  constructor
  · rintro ⟨F,ok,sub⟩
    obtain ⟨z,up⟩ := near.1 F ok
    exact expose_subset R z (simple z (off z (sub.trans up))) S (sub.trans up)
  rintro ⟨x,ok,eq⟩
  obtain ⟨z,go⟩ := extend_to_node center x ok
  have sub : S⊆active t z.val := eq ▸ go
  let F : Bases V d := ⟨active t z.val,simple z (off z sub)⟩
  exact ⟨F,near.2 F z (off z sub) rfl,sub⟩

theorem outside_peak (R : RowFrame H d) (center : ∀ h : H,(∀j,h.val j≤0) → h=0)
    (sing : N) (tightC : active t sing.val=C)
    (simple : ∀ n : N,n≠sing → (active t n.val).card=d)
    (near : ExteriorData R t sing u) (outside : v∉C) (live : basisFace R u {v})
    (positive : ∀j,0<t j) :
    ∃ o : H, (fun j => o.val j/t j) v=1 ∧
       (∀j,j≠v → o.val j/t j<1) ∧ (∀j,j≠v → 0<t j-o.val j) := by
  obtain ⟨o,ok,eq⟩ := (outside_star R center sing tightC simple near outside {v}
    (Finset.mem_singleton_self v)).mp live
  have apex : o.val v=t v := mem_active.mp (eq ▸ Finset.mem_singleton_self v)
  have strict (j : V) (ne : j≠v) : o.val j<t j := lt_of_le_of_ne (ok _) (fun same =>
    ne (Finset.mem_singleton.mp (eq ▸ mem_active.mpr same)))
  exact ⟨o,by simp [apex,(positive v).ne'],fun j ne => (div_lt_one (positive _)).mpr (strict j ne),
     fun j ne => sub_pos.mpr (strict j ne)⟩

#print axioms outside_star
#print axioms outside_peak
end KiwiLean.R420.DualPivot
