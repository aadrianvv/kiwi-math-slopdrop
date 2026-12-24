module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Coextension by a principal quotient is the actual annihilator

Evaluation at 1 identifies Hom_R(R/(x), M) with the elements of M killed by x.
An injective R-module is x-divisible for regular x. Applied to a short exact
sequence with x-divisible kernel, the annihilator functor remains exact:
correct a lift by an element of the kernel before descending it.
-/

namespace KiwiLean.R402.PrincipalQuotientAnnihilator

open Function CategoryTheory
universe u
noncomputable section
variable {R : Type u} [CommRing R]

abbrev principal (x : R) : Ideal R := Ideal.span ({x} : Set R)
abbrev QuotRing (x : R) := R ⧸ principal x
abbrev qmk (x : R) : R →+* QuotRing x := Ideal.Quotient.mk (principal x)
abbrev annFunctor (x : R) : ModuleCat.{u} R ⥤ ModuleCat.{u} (QuotRing x) :=
  ModuleCat.coextendScalars (qmk x)
abbrev Ann (x : R) (M : ModuleCat.{u} R) := (annFunctor x).obj M

/-- Read a quotient-linear coextension element at a quotient representative. -/
def eval (x : R) {M : ModuleCat.{u} R} (g : Ann x M) (s : QuotRing x) : M :=
  ModuleCat.CoextendScalars.equiv (qmk x) M g s

/-- Its value at 1 is the corresponding x-annihilated element. -/
abbrev ev (x : R) {M : ModuleCat.{u} R} (g : Ann x M) : M := eval x g 1

theorem qmk_self (x : R) : qmk x x = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem at_mk (x : R) {M : ModuleCat.{u} R} (v : Ann x M) (r : R) :
    eval x v (qmk x r) = r • ev x v := by
  let F := ModuleCat.CoextendScalars.equiv (qmk x) M v
  let one : (ModuleCat.restrictScalars (qmk x)).obj (ModuleCat.of (QuotRing x) (QuotRing x)) :=
    (1 : QuotRing x)
  have value : r • one = qmk x r := by
    change qmk x r * (1 : QuotRing x) = qmk x r
    exact mul_one _
  change F (qmk x r) = r • F one
  exact (congrArg F value.symm).trans (F.map_smul r one)

theorem ev_injective (x : R) (M : ModuleCat.{u} R) : Injective (ev x (M := M)) := by
  intro a b e
  apply ModuleCat.CoextendScalars.ext
  ext t
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective t
  change eval x a (qmk x r) = eval x b (qmk x r)
  rw [at_mk, at_mk, e]

theorem self_smul_ev (x : R) {M : ModuleCat.{u} R} (v : Ann x M) :
    x • ev x v = 0 := by
  rw [← at_mk, qmk_self]
  exact (ModuleCat.CoextendScalars.equiv (qmk x) M v).map_zero

@[simp] theorem ev_zero (x : R) (M : ModuleCat.{u} R) : ev x (0 : Ann x M) = 0 := rfl

@[simp] theorem ev_add (x : R) {M : ModuleCat.{u} R} (a b : Ann x M) :
    ev x (a + b) = ev x a + ev x b := rfl

@[simp] theorem ev_map (x : R) {M N : ModuleCat.{u} R} (f : M ⟶ N) (a : Ann x M) :
    ev x ((annFunctor x).map f a) = f (ev x a) := rfl

@[simp] theorem ev_mk_smul (x : R) {M : ModuleCat.{u} R} (v : Ann x M) (r : R) :
    ev x (qmk x r • v) = r • ev x v := by
  change eval x v (1 * qmk x r) = _
  rw [one_mul, at_mk]

theorem exists_with_ev (x : R) {M : ModuleCat.{u} R} {m : M} (hm : x • m = 0) :
    ∃ v : Ann x M, ev x v = m := by
  let f : R →ₗ[R] M := LinearMap.toSpanSingleton R M m
  have hker : (principal x : Submodule R R) ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rw [Set.singleton_subset_iff]
    exact LinearMap.mem_ker.mpr hm
  let g : (ModuleCat.restrictScalars (qmk x)).obj (ModuleCat.of (QuotRing x) (QuotRing x)) →ₗ[R] M :=
    (principal x : Submodule R R).liftQ f hker
  refine ⟨(ModuleCat.CoextendScalars.equiv (qmk x) M).symm g, ?_⟩
  change ((principal x : Submodule R R).liftQ f hker) (Submodule.Quotient.mk 1) = m
  rw [Submodule.liftQ_apply]
  exact one_smul R m

theorem injective_ann (x : R) (I : ModuleCat.{u} R) (h : CategoryTheory.Injective I) :
    CategoryTheory.Injective (Ann x I) :=
  (ModuleCat.restrictCoextendScalarsAdj (qmk x)).map_injective _ h

/-- Injective modules over R are divisible by every R-regular element. -/
theorem smul_surjective_of_injective (x : R)
    (regular : Injective (LinearMap.mulLeft R x))
    (I : ModuleCat.{u} R) (h : CategoryTheory.Injective I) :
    Surjective (fun m : I => x • m) := by
  let := h
  let : Module.Injective R I := Module.injective_module_of_injective_object R I
  intro m
  obtain ⟨F, extend⟩ := Module.Injective.out (LinearMap.mulLeft R x) regular
    (LinearMap.toSpanSingleton R I m)
  refine ⟨F 1, ?_⟩
  have main := extend 1
  change F (x * 1) = (1 : R) • m at main
  change x • F 1 = m
  rw [← map_smul F]
  rwa [one_smul R m] at main

/-- Coextension by R/(x) preserves this short exact sequence because
its source is x-divisible. -/
theorem map_shortExact_of_smul_surjective (x : R)
    (C : ShortComplex (ModuleCat.{u} R)) (hC : C.ShortExact)
    (divides : Surjective (fun m : C.X₁ => x • m)) :
    (C.map (annFunctor x)).ShortExact := by
  have inj := hC.moduleCat_injective_f
  have surj := hC.moduleCat_surjective_g
  have exactC := C.moduleCat_exact_iff.mp hC.exact
  let : Mono (C.map (annFunctor x)).f := (ModuleCat.mono_iff_injective _).mpr (by
    intro v w eq
    apply ev_injective x _
    apply inj
    have evaluated := congrArg (ev x (M := C.X₂)) eq
    change ev x ((annFunctor x).map C.f v) = ev x ((annFunctor x).map C.f w) at evaluated
    rw [ev_map, ev_map] at evaluated
    exact evaluated)
  let : Epi (C.map (annFunctor x)).g := (ModuleCat.epi_iff_surjective _).mpr (by
    intro v
    obtain ⟨w, hw⟩ := surj (ev x v)
    have lies : C.g (x • w) = 0 := by
      change C.g.hom (x • w) = 0
      rw [map_smul, hw]
      exact self_smul_ev x v
    obtain ⟨u, hu⟩ := exactC _ lies
    obtain ⟨z, hz⟩ := divides u
    change x • z = u at hz
    let w' := w - C.f z
    have torsion : x • w' = 0 := by
      dsimp only [w']
      rw [smul_sub]
      change x • w - x • C.f.hom z = 0
      rw [← map_smul, hz]
      exact sub_eq_zero.mpr hu.symm
    obtain ⟨a, ha⟩ := exists_with_ev x torsion
    refine ⟨a, ev_injective x _ ?_⟩
    rw [ShortComplex.map_g, ev_map, ha]
    change C.g.hom (w - C.f z) = ev x v
    rw [map_sub, C.moduleCat_zero_apply, sub_zero]
    exact hw)
  refine ⟨(C.map (annFunctor x)).moduleCat_exact_iff.mpr ?_⟩
  intro v hv
  have hv0 : C.g (ev x v) = 0 := by
    have evaluated := congrArg (ev x (M := C.X₃)) hv
    change ev x ((annFunctor x).map C.g v) = ev x (0 : Ann x C.X₃) at evaluated
    rwa [ev_map, ev_zero] at evaluated
  obtain ⟨u, hu⟩ := exactC _ hv0
  have torsion : x • u = 0 := by
    apply inj
    change C.f.hom (x • u) = C.f.hom 0
    rw [map_smul, map_zero, hu]
    exact self_smul_ev x v
  obtain ⟨w, ew⟩ := exists_with_ev x torsion
  refine ⟨w, ev_injective x _ ?_⟩
  rwa [ShortComplex.map_f, ev_map, ew]

end
end KiwiLean.R402.PrincipalQuotientAnnihilator
