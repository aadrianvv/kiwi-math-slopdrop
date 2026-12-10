import KiwiLean.Nill.Wave1_1HomogenizedSlice
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Set
open Polynomial
open scoped Pointwise PowerSeries Polynomial
namespace KiwiLean.Wave1_1

noncomputable def heightLattice {E K : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.Basis K ℝ E) : Submodule ℤ (E × ℝ) :=
  Submodule.span ℤ (range (A.prod (Module.Basis.singleton (PUnit : Type) ℝ)))

theorem mem_heightLattice {E K : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Module.Basis K ℝ E) (x : E × ℝ) :
    x ∈ heightLattice A ↔ x.1 ∈ Submodule.span ℤ (range A) ∧ ∃ k : ℤ, x.2 = k := by
  rw [heightLattice,(A.prod (Module.Basis.singleton (PUnit : Type) ℝ)).mem_span_iff_repr_mem ℤ x,
    A.mem_span_iff_repr_mem ℤ x.1]
  constructor
  · intro h
    refine ⟨fun i => ?_,?_⟩
    · simpa only [Module.Basis.prod_repr_inl] using h (Sum.inl i)
    · obtain ⟨z,hz⟩ := h (Sum.inr PUnit.unit)
      refine ⟨z,?_⟩
      simpa only [Module.Basis.prod_repr_inr,Module.Basis.singleton_repr, algebraMap_int_eq,Int.coe_castRingHom] using hz.symm
  · rintro ⟨h,⟨z,hz⟩⟩ (i | j)
    · simpa only [Module.Basis.prod_repr_inl] using h i
    · exact ⟨z,by simpa only [Module.Basis.prod_repr_inr,Module.Basis.singleton_repr, algebraMap_int_eq,Int.coe_castRingHom] using hz.symm⟩

/-- The usual Ehrhart series of the closed simplex in its own full-rank
lattice has a polynomial numerator of degree at most its dimension. -/
theorem lattice_simplex_series_numerator {E I K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype I]
    [Nonempty I] [Finite K] (v : I → E) (A : Module.Basis K ℝ E)
    (hv : AffineIndependent ℝ v)
    (hcard : Fintype.card I = Module.finrank ℝ E + 1)
    (hA : ∀ i, v i ∈ Submodule.span ℤ (range A)) :
    ∃ P : ℝ[X], P.natDegree < Fintype.card I ∧
      (P : ℝ⟦X⟧) = PowerSeries.mk (fun n =>
        (Nat.card {x : Submodule.span ℤ (range A) //
          (x:E) ∈ (n:ℝ) • convexHull ℝ (range v)} : ℝ)) *
        ((1 - PowerSeries.X)^(Fintype.card I)) := by
  classical
  let w (i : I) := (v i,(1:ℝ))
  have hcd : Fintype.card I = Module.finrank ℝ (E × ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self,hcard]
  let B := basisOfLinearIndependentOfCardEqFinrank (homogenized_vertices_independent v hv) hcd
  have hB (i : I) : B i = w i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank (homogenized_vertices_independent v hv) hcd) i
  let L := heightLattice A
  let H := LinearMap.snd ℝ E ℝ
  have hBL (i : I) : B i ∈ L := by
    rw [hB]
    exact (mem_heightLattice A _).mpr ⟨hA i,1,by simp [w]⟩
  have hHB (i : I) : H (B i) = 1 := by rw [hB]; rfl
  have hint (x : L) : ∃ k : ℤ, H (x:E × ℝ) = k :=
    ((mem_heightLattice A _).mp x.property).2
  have hFD : ((ZSpan.fundamentalDomain B) ∩ L.toAddSubgroup).Finite := by
    have : DiscreteTopology L.toAddSubgroup := by
      change DiscreteTopology (Submodule.span ℤ (range (A.prod (Module.Basis.singleton (PUnit : Type) ℝ))))
      infer_instance
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      (ZSpan.fundamentalDomain_isBounded B) inferInstance
  let : Fintype ↥((ZSpan.fundamentalDomain B) ∩ L.toAddSubgroup) := hFD.fintype
  have : Finite {r : L // (r : E × ℝ) ∈ ZSpan.fundamentalDomain B} :=
    Finite.of_injective (fun r => (⟨r.val.val,r.property,r.val.property⟩ :
      ↥((ZSpan.fundamentalDomain B) ∩ L.toAddSubgroup))) (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun t : ↥((ZSpan.fundamentalDomain B) ∩ L.toAddSubgroup) => t.val) h)))
  obtain ⟨P,hP,he⟩ := cone_series_numerator B L hBL H hHB hint
  refine ⟨P,hP,he.trans ?_⟩
  congr 1
  congr 1
  funext n
  congr 1
  let X := {x : {x : L // ∀ i, 0 ≤ B.repr (x:E × ℝ) i} // H (x.val:E × ℝ) = n}
  let Y := {x : Submodule.span ℤ (range A) // (x:E) ∈ (n:ℝ) • convexHull ℝ (range v)}
  let castN (x : X) : ((x.val : E × ℝ).1,(n:ℝ)) = (x.val : E × ℝ) :=
    Prod.ext rfl x.property.symm
  let φ (x : X) : Y :=
    ⟨⟨(x.val:E × ℝ).1,((mem_heightLattice A _).mp x.val.val.property).1⟩,
      (homogenized_slice_eq_dilate v B hB n _).mp (by rw [castN x]; exact x.val.property)⟩
  let ψ (y : Y) : X := ⟨⟨⟨((y.val:E),(n:ℝ)),(mem_heightLattice A _).mpr
    ⟨y.val.property,n,by simp⟩⟩,(homogenized_slice_eq_dilate v B hB n _).mpr y.property⟩,rfl⟩
  exact Nat.card_congr ⟨φ,ψ,fun x => Subtype.ext (Subtype.ext (Subtype.ext (castN x))),
    fun _ => rfl⟩

#print axioms lattice_simplex_series_numerator
end KiwiLean.Wave1_1
