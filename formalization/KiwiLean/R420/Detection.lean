module

public import KiwiLean.R420.Descent
public import KiwiLean.R420.Derivatives

public section

/-! # Detection after adjoining the sum of the variables -/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

variable {V K : Type*} [Field K] [Fintype V] {d m : ℕ}
    (Δ : Complex V) (θ : Fin d → V → K)

@[expose] def ell : MvPolynomial V K := ∑ i, X i

theorem ell_hom : (ell (V:=V) (K:=K)).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X K i

theorem reduced_sum :
    Δ.reduced (prepend 1 θ) = Δ.reduced θ ⊔ Ideal.span {ell} := by
  have eq : Set.range (fun i => form (prepend 1 θ i)) =
      insert ell (Set.range fun i => form (θ i)) := by
    ext p
    have e : form (1 : V → K) = ell := by simp [ell,form]
    simp only [Set.mem_range,Fin.exists_fin_succ,prepend_zero,prepend_succ,e,
      Set.mem_insert_iff,eq_comm]
  rw [Complex.reduced,eq,Ideal.span_insert,Complex.reduced,sup_comm (Ideal.span {ell}),
    sup_assoc]

theorem ell_component (p : MvPolynomial V K) (m : ℕ) :
    homogeneousComponent (m+1) (ell*p) = ell * homogeneousComponent m p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add,map_add,map_add,mul_add,hp,hq]
  | monomial n c =>
    have hn := isHomogeneous_monomial (d:=n) c rfl
    rw [homogeneousComponent_of_mem (ell_hom.mul hn),homogeneousComponent_of_mem hn,
      Nat.add_comm 1]
    simp only [Nat.add_right_cancel_iff]
    split <;> simp

local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "π" => Canonical.project Δ θ
local notation "L" => (∑ i, vertex Δ θ i)

theorem ell_image : π ell = L := by simp only [ell,map_sum,vertex]

theorem multiple {p : MvPolynomial V K} (hp : p.IsHomogeneous (m+1))
    (h : p ∈ Δ.reduced (prepend 1 θ)) : ∃ b ∈ U ^ m, L * b = π p := by
  rw [reduced_sum] at h
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hb
  refine ⟨π (homogeneousComponent m q),?_,?_⟩
  · rw [← component]
    exact ⟨_,homogeneousComponent_mem _ _,rfl⟩
  have hz : π (homogeneousComponent (m+1) a) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem (graded Δ θ) ha _)
  rw [← homogeneousComponent_eq_self hp,map_add,ell_component,map_add,hz,zero_add,map_mul,
    ell_image]

theorem invisible_of_ann {p : MvPolynomial V K} (hp : p.IsHomogeneous 1)
    (ann : ∀ q : MvPolynomial V K, q.IsHomogeneous m → p*q ∈ Δ.reduced (prepend 1 θ)) :
    Invisible U m L (π p) := by
  intro a ha
  rw [← component] at ha
  obtain ⟨q,hq,rfl⟩ := ha
  have pure := (mem_homogeneousSubmodule _ _).mp hq
  have e : (p*q).IsHomogeneous (m+1) := by rw [Nat.add_comm]; exact hp.mul pure
  rw [AlgHom.toLinearMap_apply,← map_mul]
  exact multiple Δ θ e (ann q pure)

variable {Δ θ} {tr : Canonical.Ring Δ θ →ₗ[K] K}

theorem detection [FiniteDimensional K (Canonical.Ring Δ θ)] [CharZero K]
    (soc : Socle (linear Δ θ) d tr) (hd : d = m+1+(m+1))
    (an : Anisotropic (linear Δ θ) (m+1))
    (dirs : FullVariation (linear Δ θ) (∑ i, vertex Δ θ i)) (cut : Bounded Δ (m+2)) :
    Detects (Δ.reduced (prepend 1 θ)) m := by
  intro p hp ann
  have hl : L ∈ U := Submodule.sum_mem _ (fun i _ => Submodule.subset_span (Set.mem_range_self i))
  have inv := invisible_of_ann Δ θ hp ann
  obtain ⟨F,rep,swap⟩ := exchange soc hd an hl dirs inv
  obtain ⟨c,hc⟩ := descent soc cut (k:=m) (by omega) (by omega)
    (fun a => (F a : A)) (fun a => (F a).property) swap
  have eq : π p = c • L := by
    apply sub_eq_zero.mp
    apply soc.strip (j:=m) (i:=1) (by omega)
    · apply Submodule.sub_mem
      · rw [← component]
        exact ⟨_,hp,rfl⟩
      rw [pow_one]
      exact Submodule.smul_mem _ c hl
    intro b hb
    let a : ↥(U ^ m : Submodule K A) := ⟨b,hb⟩
    change (π p - c • L) * (a:A) = 0
    rw [sub_mul,← rep,hc,mul_smul_comm,smul_mul_assoc,sub_self]
  rw [reduced_sum]
  have zero : π (p - c • ell) = 0 := by rw [map_sub,map_smul,ell_image,eq,sub_self]
  have mem : p - c • ell ∈ Δ.reduced θ := Ideal.Quotient.eq_zero_iff_mem.mp zero
  refine Submodule.mem_sup.mpr ⟨_,mem,c • ell,?_,sub_add_cancel ..⟩
  rw [← C_mul']
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)

#print axioms detection
end KiwiLean.R420
