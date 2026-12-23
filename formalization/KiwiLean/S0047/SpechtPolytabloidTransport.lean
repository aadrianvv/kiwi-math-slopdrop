import KiwiLean.S0047.TableauCoordinates
import TauCeti.RepresentationTheory.Symmetric.Specht.Module

/-! On a literal tabloid coset the rational-to-complex comparison sends the tabloid to the
delta function of its row word. Its restriction to the actual Specht subspace is nonzero. -/
namespace KiwiLean.S0047
open OAI.Saxl TauCeti
noncomputable section

abbrev TTabloid (μ : YoungDiagram) := Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ)

def cosetRowWord (μ : YoungDiagram) (q : TTabloid μ) : Fin μ.card → Fin (μ.colLen 0) :=
  rowWord (Classical.choose (YoungTableau.tabloid_surjective q)).symm

@[simp] theorem cosetRowWord_tabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    cosetRowWord μ t.tabloid = rowWord t.symm := by
  apply word_eq_iff_rowIndex_eq.mpr
  apply YoungTableau.tabloid_eq_iff_rowIndex_eq.mp
  exact Classical.choose_spec (YoungTableau.tabloid_surjective t.tabloid)

theorem cosetRowWord_smul {μ : YoungDiagram} (g : Equiv.Perm (Fin μ.card)) (q : TTabloid μ) :
    cosetRowWord μ (g • q) = cosetRowWord μ q ∘ g.symm := by
  obtain ⟨t,rfl⟩ := YoungTableau.tabloid_surjective q
  rw [←YoungTableau.tabloid_relabel,cosetRowWord_tabloid,cosetRowWord_tabloid,word_relabel]

private theorem same_subgroup_sum {G A : Type*} [Group G] [AddCommMonoid A]
    {S T : Subgroup G} (hs : S=T) (s : Fintype S) (t : Fintype T) (f : G → A) :
    (@Finset.univ S s).sum (fun x => f x.val) = (@Finset.univ T t).sum (fun x => f x.val) := by
  subst T
  have he : s=t := Subsingleton.elim _ _
  rw [he]

theorem tabloidWordLinear_polytabloid {μ : YoungDiagram} (t : YoungTableau μ) :
    tabloidWordLinear (cosetRowWord μ) (t.polytabloid (R := ℚ)) = polytabloid t.symm := by
  classical
  rw [YoungTableau.polytabloid_eq_sum]
  have h := wordLinear_columnSum t.symm (cosetRowWord μ) cosetRowWord_smul t.tabloid
    (cosetRowWord_tabloid t)
  rw [←h]
  apply congrArg (tabloidWordLinear (cosetRowWord μ))
  exact same_subgroup_sum (columnGroup_symmetric_tableau t).symm _ _ (fun g : Equiv.Perm (Fin μ.card) =>
    ((Equiv.Perm.sign g : ℤ) : ℚ) • MonoidAlgebra.single (g • t.tabloid) 1)

private theorem tabloidWordLinear_mem {μ : YoungDiagram} (t : Tableau μ.card μ)
    (x : (permutationModule (R := ℚ) (shapePartition μ)).V)
    (hx : x ∈ spechtSubrepresentation (R := ℚ) μ) :
    tabloidWordLinear (cosetRowWord μ) x ∈ (spechtSub t).toSubmodule := by
  change x ∈ (spechtSubrepresentation (R:=ℚ) μ).toSubmodule at hx
  rw [spechtSubrepresentation_eq_span_orbit t.symm] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g,rfl⟩ := hy
    rw [tabloidWordLinear_equivariant _ cosetRowWord_smul, tabloidWordLinear_polytabloid]
    exact Submodule.subset_span ⟨g,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [map_smul]
    exact ((spechtSub t).toSubmodule.restrictScalars ℚ).smul_mem a hx

def rationalSpechtToWords {μ : YoungDiagram} (t : Tableau μ.card μ) :
    (spechtSubrepresentation (R:=ℚ) μ).toSubmodule →ₗ[ℚ] Specht t :=
  LinearMap.codRestrict ((spechtSub t).toSubmodule.restrictScalars ℚ)
    ((tabloidWordLinear (cosetRowWord μ)).comp (spechtSubrepresentation (R:=ℚ) μ).toSubmodule.subtype)
    (fun x => tabloidWordLinear_mem t x x.property)

theorem rationalSpechtToWords_equivariant {μ : YoungDiagram} (t : Tableau μ.card μ)
    (g : Equiv.Perm (Fin μ.card)) (x : (spechtSubrepresentation (R:=ℚ) μ).toSubmodule) :
    rationalSpechtToWords t ((spechtSubrepresentation (R:=ℚ) μ).toRepresentation g x) =
    spechtRep t g (rationalSpechtToWords t x) :=
  Subtype.ext (tabloidWordLinear_equivariant _ cosetRowWord_smul g x.val)

theorem rationalSpechtToWords_nonzero {μ : YoungDiagram} (t : Tableau μ.card μ) :
    ∃ x, rationalSpechtToWords t x ≠ 0 := by
  refine ⟨⟨YoungTableau.polytabloid (R:=ℚ) t.symm,polytabloid_mem_spechtSubrepresentation t.symm⟩,?_⟩
  intro h
  have hh := congrArg (fun v : Specht t => (v : WordSpace μ.card (μ.colLen 0)) (rowWord t)) h
  change tabloidWordLinear (cosetRowWord μ) (YoungTableau.polytabloid (R:=ℚ) t.symm) (rowWord t) = 0 at hh
  rw [tabloidWordLinear_polytabloid, Equiv.symm_symm, polytabloid_rowWord] at hh
  exact one_ne_zero hh

#print axioms rationalSpechtToWords_nonzero
#print axioms rationalSpechtToWords_equivariant
end
end KiwiLean.S0047
