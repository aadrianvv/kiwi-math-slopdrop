module

public import KiwiLean.R420.Exchange
public import KiwiLean.P26a.TopDegree
public import KiwiLean.P26a.LowerSocle

public section

/-! # Complementary pairings of arbitrary degree -/
noncomputable section
namespace KiwiLean.R420
open Module MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical P26a.FaceRing.Stars
set_option autoImplicit false

variable {V A K : Type*} [Field K] [CommRing A] [Algebra K A]
    {U : Submodule K A} {tr : A →ₗ[K] K} {d i j : ℕ}

namespace Socle
variable (h : Socle U d tr)
include h

theorem strip (bound : i+j ≤ d) {x : A} (hx : x ∈ U ^ i)
    (ann : ∀ y ∈ U ^ j, x*y = 0) : x = 0 := by
  induction j generalizing i x with
  | zero =>
    simpa only [mul_one] using ann 1 (by rw [pow_zero]; exact Submodule.one_le.mp le_rfl)
  | succ j ih =>
    apply h.lower i (by omega) _ hx
    intro u hu
    apply ih (i:=i+1) (by omega)
    · rw [pow_succ']
      exact Submodule.mul_mem_mul hu hx
    intro y hy
    rw [mul_comm u,mul_assoc]
    exact ann _ (by rw [pow_succ']; exact Submodule.mul_mem_mul hu hy)

theorem separate (eq : i+j=d) {x : A} (hx : x ∈ U ^ i)
    (ann : ∀ y ∈ U ^ j, tr (x*y) = 0) : x = 0 := by
  apply h.strip eq.le hx
  intro y hy
  exact h.top _ (by rw [← eq,pow_add]; exact Submodule.mul_mem_mul hx hy) (ann _ hy)

variable [FiniteDimensional K A]

theorem represent (eq : i+j=d) (f : A →ₗ[K] K) :
    ∃ a ∈ U ^ i, ∀ b ∈ U ^ j, tr (a*b) = f b := by
  let M := U ^ i
  let N := U ^ j
  let g : N →ₗ[K] Dual K M := LinearMap.mk₂ K (fun (b : N) (a : M) => tr ((a:A)*b))
    (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp)
  have inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
    intro b hb
    apply Subtype.ext
    apply h.separate (i:=j) (j:=i) (by omega) b.property
    intro a ha
    rw [mul_comm]
    exact congrArg (fun z : Dual K M => z ⟨a,ha⟩) (LinearMap.mem_ker.mp hb)
  obtain ⟨u,hu⟩ := g.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  obtain ⟨a,ha⟩ := (Module.evalEquiv K M).surjective ((f.comp N.subtype).comp u)
  refine ⟨a,a.property,fun b hb => ?_⟩
  let z : N := ⟨b,hb⟩
  change Module.evalEquiv K M a (g z) = f z
  rw [ha,LinearMap.comp_apply,show u (g z) = z from DFunLike.congr_fun hu z]
  rfl

end Socle

variable [DecidableEq V] [Fintype V] {Δ : Complex V} {θ : Fin d → V → K}

theorem sphere_socle [HomologyField K] (h : Complex.HomologySphere d Δ) (piv : Pivots Δ θ) :
    ∃ tr : Canonical.Ring Δ θ →ₗ[K] K, Socle (linear Δ θ) d tr := by
  have lower (i : ℕ) (hi : i < d) (x : Canonical.Ring Δ θ) (hx : x ∈ linear Δ θ ^ i)
      (ann : ∀ u ∈ linear Δ θ, u*x = 0) : x = 0 := by
    rw [← component] at hx
    obtain ⟨p,hp,rfl⟩ := hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply no_socle h piv hi ((mem_homogeneousSubmodule _ _).mp hp)
    intro v
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Canonical.project Δ θ (X v * p) = 0
    rw [map_mul]
    exact ann _ (Submodule.subset_span (Set.mem_range_self v))
  obtain ⟨z,hz⟩ := top_span h piv.interpolate
  obtain ⟨π,hπ⟩ := projection Δ θ d
  by_cases zero : z = 0
  · rw [zero,Submodule.span_zero_singleton] at hz
    exact ⟨0,lower,fun a ha _ => hz ha,fun _ _ _ _ => rfl⟩
  obtain ⟨f,nz,_⟩ := Submodule.exists_le_ker_of_notMem
    (K:=K) (p:=(⊥ : Submodule K (Canonical.Ring Δ θ))) zero
  refine ⟨f.comp π,lower,?_,?_⟩
  · intro a ha test
    rw [LinearMap.comp_apply,hπ d a ha,ite_eq_left rfl] at test
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (hz ha)
    rw [map_smul,smul_eq_mul] at test
    rw [(mul_eq_zero.mp test).resolve_right nz,zero_smul]
  intro k hk a ha
  rw [LinearMap.comp_apply,hπ _ _ ha,ite_eq_right hk.ne',map_zero]

#print axioms sphere_socle
#print axioms Socle.represent
end KiwiLean.R420
