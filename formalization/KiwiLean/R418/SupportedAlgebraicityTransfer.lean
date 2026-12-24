import KiwiLean.R418.IntrinsicAlgebraicity
import KiwiLean.R418.SupportedBlockActions
import KiwiLean.R418.OmegaPartitionCongruences

/-! A true block action may have more motions when other blocks move. Nonetheless a
finite characteristic algebraic class for the supported group remains finite under
the larger point stabilizer: the latter normalizes the supported action. -/
namespace KiwiLean.R418
open OccupiedSetPattern WeightedGraphInflation OmegaShell IntrinsicAlgebraicity
universe u
namespace CanonicalLayers
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

theorem supported_normalized (G:Subgroup (Equiv.Perm α)) (C:Set α) (g:G) (keep:∀x,g.val x∈C ↔ x∈C)
    (p:Equiv.Perm C) (hp:p∈supportedGroup G C) :
    (g.val.subtypePerm keep)⁻¹*p*(g.val.subtypePerm keep)∈supportedGroup G C := by
  let h:=g.val.subtypePerm keep
  obtain ⟨k,inside,off⟩:=(supportedGroup_iff G C p).mp hp
  apply (supportedGroup_iff G C _).mpr
  refine ⟨g⁻¹*k*g,?_,?_⟩
  · intro t
    exact congrArg g.val.symm (inside (h t))
  · intro x outside
    change g.val.symm (k.val (g.val x))=x
    rw [off _ (fun e=>outside ((keep x).mp e)),g.val.symm_apply_apply]

theorem algebraic_image_of_normalizer {H:Subgroup (Equiv.Perm α)} (h:Equiv.Perm α)
    (normal:∀p:Equiv.Perm α,p∈H→h⁻¹*p*h∈H) {x y:α} (alg:Algebraic H x y) :
    Algebraic H (h x) (h y) := by
  apply (finite_stabilizer_orbit_iff H _ _).mp
  apply (((finite_stabilizer_orbit_iff H _ _).mpr alg).image h).subset
  rintro z ⟨g,fg,rfl⟩
  let p:H:=⟨h⁻¹*g.val*h,normal g.val g.property⟩
  refine ⟨p.val y,⟨p,h.symm_apply_eq.mpr fg,rfl⟩,h.apply_symm_apply _⟩

/-- If the supported action on this fine block is oligomorphic, a locally algebraic
point above x is genuinely algebraic above x for the ambient group. There is no
assumption that a setwise block stabilizer splits or equals the supported group. -/
theorem algebraic_ambient_of_supported (D:InvariantBlockSystem G) (b:Quotient D.val)
    (fin:∀n,Finite (TupleOrbits (supportedGroup G (cells (Quotient.mk D.val) b)) (cells (Quotient.mk D.val) b) n))
    (x y:cells (Quotient.mk D.val) b) (alg:Algebraic (supportedGroup G (cells (Quotient.mk D.val) b)) x y) :
    Algebraic G x.val y.val := by
  classical
  let C:=cells (Quotient.mk D.val) b
  let H:=supportedGroup G C
  have bounded: {v:C|Algebraic H x v}.Finite:=by
    rcases finite_or_infinite C with sm|inf
    · let : Finite C:=sm; exact Set.toFinite _
    · let : Infinite C:=inf; exact finite_point_algebraic_closure H fin x
  apply (finite_stabilizer_orbit_iff G _ _).mp
  apply (bounded.image (fun v:C=>v.val)).subset
  rintro z ⟨g,fx,rfl⟩
  have gb:classAction D g b=b:=by
    calc classAction D g b=classAction D g (Quotient.mk D.val x.val):=congrArg _ x.property.symm
         _ = Quotient.mk D.val x.val:=congrArg (Quotient.mk D.val) fx
         _ = b:=x.property
  have keep (t:α):g.val t∈C↔t∈C:=by
    change classAction D g (Quotient.mk D.val t)=b ↔ Quotient.mk D.val t=b
    exact ⟨fun h=>(classAction D g).injective (h.trans gb.symm),fun h=>(congrArg (classAction D g) h).trans gb⟩
  let h:=g.val.subtypePerm keep
  have setx:h x=x:=Subtype.ext fx
  have newAlg:=algebraic_image_of_normalizer h (supported_normalized G C g keep) alg
  exact ⟨h y,setx ▸ newAlg,rfl⟩

#print axioms supported_normalized
#print axioms algebraic_ambient_of_supported
end CanonicalLayers
end KiwiLean.R418
