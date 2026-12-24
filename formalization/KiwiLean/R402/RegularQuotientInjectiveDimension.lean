module

public import KiwiLean.R402.PrincipalQuotientInjectiveDimension

@[expose] public section

/-!
# Injective dimension drops under a regular principal quotient

Embed R into an injective I and write Q = I/R. Choose y in I with xy
equal to the image of 1. Its image q in Q is killed by x. The map
Ann_I(x) ⊕ R/(x) → Ann_Q(x) sending (u,a) to πu + a q is surjective.
Correct an arbitrary lift i by a y where xi is the image of a.
The second coordinate vanishes on the kernel, so it descends as an
actual retraction of the quotient into the coextended cokernel.
-/

namespace KiwiLean.R402.RegularQuotientInjectiveDimension

open Function CategoryTheory
open PrincipalQuotientAnnihilator PrincipalQuotientInjectiveDimension

universe u
noncomputable section
variable {R : Type u} [CommRing R]

/-- A principal quotient is an actual retract of the annihilator of
the cokernel of R → I whenever I is divisible by the element. -/
theorem quotient_retract_ann (x : R)
    {I Q : ModuleCat.{u} R} (i : ModuleCat.of R R ⟶ I) (π : I ⟶ Q)
    (iInj : Injective i) (πSurj : Surjective π) (sequence : Function.Exact i π)
    (divisible : Surjective (fun z : I => x • z)) :
    Nonempty (Retract (ModuleCat.of (QuotRing x) (QuotRing x)) (Ann x Q)) := by
  have zero (a : R) : π (i a) = 0 := (sequence (i a)).mpr ⟨a, rfl⟩
  have lin (a b : R) : i (a * b) = a • i b := i.hom.map_smul a b
  obtain ⟨y, hy⟩ := divisible (i 1)
  change x • y = i 1 at hy
  have qTorsion : x • π y = 0 := by
    change x • π.hom y = 0
    rw [← map_smul, hy]
    exact zero 1
  obtain ⟨q, hq⟩ := exists_with_ev x qTorsion
  let F : Ann x I × QuotRing x →ₗ[QuotRing x] Ann x Q :=
    ((annFunctor x).map π).hom.coprod (LinearMap.toSpanSingleton (QuotRing x) (Ann x Q) q)
  have evalF (u : Ann x I) (a : R) :
      ev x (F (u, qmk x a)) = π (ev x u) + a • π y := by
    change ev x ((annFunctor x).map π u + qmk x a • q) = _
    rw [ev_add, ev_map, ev_mk_smul, hq]
  have surjF : Surjective F := by
    intro v
    obtain ⟨z, hz⟩ := πSurj (ev x v)
    have killed : π (x • z) = 0 := by
      change π.hom (x • z) = 0
      rw [map_smul, hz]
      exact self_smul_ev x v
    obtain ⟨b, hb⟩ := (sequence (x • z)).mp killed
    have torsion : x • (z - b • y) = 0 := by
      rw [smul_sub, smul_comm x b y, hy, ← lin, mul_one, hb, sub_self]
    obtain ⟨u, hu⟩ := exists_with_ev x torsion
    refine ⟨(u, qmk x b), ev_injective x Q ?_⟩
    rw [evalF, hu]
    change π.hom (z - b • y) + b • π.hom y = ev x v
    rw [map_sub, map_smul, sub_add_cancel]
    exact hz
  let second := LinearMap.snd (QuotRing x) (Ann x I) (QuotRing x)
  have ker : LinearMap.ker F ≤ LinearMap.ker second := by
    rintro ⟨u,a⟩ inKer
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    have eq := congrArg (ev x (M := Q)) (LinearMap.mem_ker.mp inKer)
    change ev x (F (u,qmk x b)) = ev x (0 : Ann x Q) at eq
    rw [evalF, ev_zero] at eq
    have eq' : π (ev x u + b • y) = 0 := by
      change π.hom (ev x u + b • y) = 0
      rw [map_add, map_smul]
      exact eq
    obtain ⟨c, hc⟩ := (sequence _).mp eq'
    have bx : x * c = b := by
      apply iInj
      rw [lin, hc, smul_add, self_smul_ev, zero_add, smul_comm x b y, hy, ← lin, mul_one]
    have qb : qmk x b = 0 := by rw [← bx, map_mul, qmk_self, zero_mul]
    exact LinearMap.mem_ker.mpr qb
  let retraction := (F.liftOfSurjective surjF) ⟨second, ker⟩
  let inclusion := F.comp (LinearMap.inr (QuotRing x) (Ann x I) (QuotRing x))
  refine ⟨{ i := ModuleCat.ofHom inclusion
            r := ModuleCat.ofHom retraction
            retract := ?_ }⟩
  apply ModuleCat.hom_ext
  refine LinearMap.ext ?_
  intro a
  change retraction (F (0,a)) = a
  exact LinearMap.equivOfSurjective_apply surjF ker

/-- A true regular quotient lowers the supplied intrinsic injective
dimension bound by one. No Gorenstein/socle conclusion is built into its
premises. -/
theorem injectiveDimensionLE_quotient_of_regular (x : R)
    (regular : Injective (LinearMap.mulLeft R x)) (n : ℕ)
    (bound : HasInjectiveDimensionLE (ModuleCat.of R R) (n+1)) :
    HasInjectiveDimensionLE (ModuleCat.of (QuotRing x) (QuotRing x)) n := by
  let P := (EnoughInjectives.presentation (ModuleCat.of R R)).some
  let C := presentationComplex P
  have sec : C.ShortExact := presentationComplex_shortExact P
  have injI : CategoryTheory.Injective C.X₂ := P.injective
  have dI : Surjective (fun i : C.X₂ => x • i) :=
    smul_surjective_of_injective x regular C.X₂ injI
  have dQ : Surjective (fun j : C.X₃ => x • j) :=
    smul_surjective_of_surjective_hom C.g sec.moduleCat_surjective_g x dI
  have dimQ : HasInjectiveDimensionLE C.X₃ n :=
    (sec.hasInjectiveDimensionLT_X₃_iff n injI).mpr bound
  let : HasInjectiveDimensionLE (Ann x C.X₃) n :=
    injectiveDimensionLE_ann_of_smul_surjective x regular n C.X₃ dQ dimQ
  obtain ⟨ret⟩ := quotient_retract_ann x C.f C.g sec.moduleCat_injective_f
    sec.moduleCat_surjective_g ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp sec.exact) dI
  exact ret.hasInjectiveDimensionLT (n+1)

end
end KiwiLean.R402.RegularQuotientInjectiveDimension
