import KiwiLean.R420.CircuitExteriorGeometry
import KiwiLean.R420.CircuitInterior
import KiwiLean.R420.CircuitFaces

/-! # The two signed interior simplices are not in the true exterior

The relation annihilates both real supporting rows, giving exact balance
of their nonnegative slack differences on the circuit. Saturation of
either sign class would force the exterior vertex to equal the unique
singular vertex. Thus the abstract noncontainment input to the face
and h-vector calculation is a theorem for the actual geometry.
-/
noncomputable section
namespace KiwiLean.R420.DualPivot
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {c t : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

def minusPart (C : Finset V) (c : V→ℝ) := C.filter fun j=>c j<0
def plusPart (C : Finset V) (c : V→ℝ) := C.filter fun j=>0<c j

theorem sign_parts (circ : Wall.NormalizedRelation θ C w c) (fit : Wall.DeleteFit θ C) :
    minusPart C c∪plusPart C c=C ∧ Disjoint (minusPart C c) (plusPart C c) := by
  classical
  constructor
  · ext j
    simp only [minusPart,plusPart,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h=>h.elim And.left And.left
    intro jC
    rcases lt_or_gt_of_ne ((Wall.support_exact circ fit _).mpr jC) with neg|pos
    · exact .inl ⟨jC,neg⟩
    exact .inr ⟨jC,pos⟩
  exact Finset.disjoint_left.mpr fun _ hj hk=>
    (Finset.mem_filter.mp hj).2.not_gt (Finset.mem_filter.mp hk).2

def exteriorFacets (t : V→ℝ) (s : Nodes H t) : Finset (Finset V) := by
  classical
  exact (Finset.univ.erase s).image (fun n=>active t n.val)

theorem true_exterior_avoids (circ : Wall.NormalizedRelation θ C w c) (fit : Wall.DeleteFit θ C)
    (sing : N) (tightC : active t sing.val=C) :
    ¬ Wall.faceOf (exteriorFacets t sing) (minusPart C c) ∧
    ¬ Wall.faceOf (exteriorFacets t sing) (plusPart C c) := by
  classical
  obtain ⟨all,dis⟩ := sign_parts circ fit
  have avoid (n : N) (ne : n≠sing) : ¬minusPart C c⊆active t n.val ∧ ¬plusPart C c⊆active t n.val := by
    let s (j : V) := t j-n.val.val j
    have bal : ∑ j∈minusPart C c∪plusPart C c,c j*s j=0 := by
      rw [all]
      calc
        _ = ∑ j∈C,(sing.val.val j-n.val.val j)*c j := Finset.sum_congr rfl fun j hj=>by
          rw [mem_active.mp (tightC ▸ hj),mul_comm]
        _ = ∑ j,(sing.val.val j-n.val.val j)*c j :=
          Finset.sum_subset (Finset.subset_univ _) (fun j _ hj=>by rw [circ.offC j hj,mul_zero])
        _ = Wall.value c sing.val.val-Wall.value c n.val.val := by
          simp only [Wall.value,sub_mul,Finset.sum_sub_distrib]
        _ = 0 := by rw [circ.annihilate _ sing.val.property,circ.annihilate _ n.val.property,sub_self]
    have bad : ∃ j∈minusPart C c∪plusPart C c,s j≠0 := by
      rw [all]
      by_contra! h
      apply ne
      apply Subtype.ext
      apply sing.property.2
      intro j hj
      exact (sub_eq_zero.mp (h j (tightC ▸ hj))).symm.trans (mem_active.mp hj).symm
    obtain ⟨nd,np⟩ := Wall.interior_not_on_exterior dis c s bal
      (fun _ hj=>(Finset.mem_filter.mp hj).2) (fun _ hj=>(Finset.mem_filter.mp hj).2)
      (fun j _=>sub_nonneg.mpr (n.property.1 j)) bad
    exact ⟨fun h=>nd fun j hj=>sub_eq_zero.mpr (mem_active.mp (h hj)).symm,
      fun h=>np fun j hj=>sub_eq_zero.mpr (mem_active.mp (h hj)).symm⟩
  constructor <;> rintro ⟨F,hF,sub⟩ <;> obtain ⟨z,zs,rfl⟩ := Finset.mem_image.mp hF
  · exact (avoid z (Finset.mem_erase.mp zs).1).1 sub
  exact (avoid z (Finset.mem_erase.mp zs).1).2 sub

theorem basisFace_of_table (R : RowFrame H d) (size : C.card=d+1)
    (sing : N) (simple : ∀z : N,z≠sing → (active t z.val).card=d)
    {u : V→ℝ} (P : Finset V) (PC : P⊆C)
    (table : ∀F : Bases V d,Feasible u (R.row F u) ↔
      (∃z : N,z≠sing ∧ F.val=active t z.val) ∨ ∃j∈P,F.val=C.erase j) (S : Finset V) :
    basisFace R u S ↔ Wall.faceOf (exteriorFacets t sing∪P.image (fun j=>C.erase j)) S := by
  classical
  rw [Wall.exterior_union]
  constructor
  · rintro ⟨F,ok,sub⟩
    rcases (table F).mp ok with ⟨z,ne,eq⟩|⟨j,jP,eq⟩
    · exact .inl ⟨_,Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,eq.symm⟩,sub⟩
    exact .inr ⟨_,Finset.mem_image.mpr ⟨j,jP,eq.symm⟩,sub⟩
  rintro (⟨F,hF,sub⟩|⟨F,hF,sub⟩)
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hF
    have ne := (Finset.mem_erase.mp hz).1
    let F : Bases V d := ⟨active t z.val,simple z ne⟩
    exact ⟨F,(table F).mpr (.inl ⟨z,ne,rfl⟩),sub⟩
  obtain ⟨j,jP,rfl⟩ := Finset.mem_image.mp hF
  let F : Bases V d := ⟨C.erase j,by have := Finset.card_erase_add_one (PC jP); omega⟩
  exact ⟨F,(table F).mpr (.inr ⟨j,jP,rfl⟩),sub⟩

#print axioms true_exterior_avoids
#print axioms basisFace_of_table
end KiwiLean.R420.DualPivot
