module

public import KiwiLean.R420.Socle
public import KiwiLean.P26a.Prolongation

public section

/-! # Prolonging a symmetric family in the reduced face ring

The generalized Euler identity from P26a shows that differentiating a
homogeneous defining relation in a symmetric direction produces a socle
element. Below the top degree it vanishes. The derivation therefore
descends to the quotient itself and duality integrates it in one step.
-/
noncomputable section
namespace KiwiLean.R420
open Module MvPolynomial P26a.FaceRing P26a.FaceRing.Canonical
open P26a.PencilBridge.Prolongation
set_option autoImplicit false

variable {V K : Type*} [Field K] {Δ : Complex V} {d k r : ℕ}

@[expose] def Bounded (Δ : Complex V) (r : ℕ) := ∀ s, Δ.Missing s → s.card ≤ r

variable [Fintype V] {θ : Fin d → V → K} {tr : Canonical.Ring Δ θ →ₗ[K] K}

theorem on_vertices {b : (Canonical.Ring Δ θ)} (hz : ∀ i, (vertex Δ θ) i * b = 0) : ∀ a ∈ (linear Δ θ), a*b = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a h => obtain ⟨i,rfl⟩ := h; exact hz i
  | zero => rw [zero_mul]
  | add a c _ _ ha hc => rw [add_mul,ha,hc,zero_add]
  | smul t a _ ha => rw [smul_mul_assoc,ha,smul_zero]

variable (soc : Socle (linear Δ θ) d tr) (f : V → (Canonical.Ring Δ θ))
    (deg : ∀ i, f i ∈ (linear Δ θ) ^ (k+1)) (sym : ∀ i j, (vertex Δ θ) i * f j = (vertex Δ θ) j * f i)
    (cut : Bounded Δ r) (bound : k+r < d) (lt : k+1 < d)

private theorem formula (p : MvPolynomial V K) :
    along (Canonical.project Δ θ) f p = ∑ i, f i * Canonical.project Δ θ (pderiv i p) := by
  let ψ := Canonical.project Δ θ
  induction p using MvPolynomial.induction_on with
  | C c =>
    have one : along ψ f 1 = 0 := by
      have h := along_mul ψ f 1 1
      rw [one_mul,map_one ψ,mul_one,one_mul] at h
      exact (add_left_cancel ((add_zero _).trans h)).symm
    rw [C_eq_smul_one,map_smul,one,smul_zero]
    simp
  | add p q hp hq => simp only [map_add,mul_add,Finset.sum_add_distrib,hp,hq]
  | mul_X p i hp =>
    have h : along ψ f (X i) = ∑ j, f j * ψ (pderiv j (X i)) := by
      rw [along_X,Finset.sum_eq_single i]
      · rw [pderiv_X_self,map_one,mul_one]
      · intro j _ ne
        rw [pderiv_X_of_ne (Ne.symm ne),map_zero,mul_zero]
      · simp
    rw [along_mul,hp,h]
    simp only [ψ,pderiv_mul,map_add,map_mul,mul_add,Finset.sum_add_distrib,
      Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm (Canonical.project Δ θ p)]

include soc deg sym in
private theorem vanish {p : MvPolynomial V K} {j : ℕ}
    (hom : p.IsHomogeneous j) (zero : (Canonical.project Δ θ) p = 0) (h : k+1+(j-1) < d) :
    along (Canonical.project Δ θ) f p = 0 := by
  apply soc.lower _ h
  · rw [pow_add]
    rw [formula]
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (deg i) ?_
    rw [← component]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hom.pderiv,rfl⟩
  apply on_vertices
  intro i
  rw [vertex,euler (Canonical.project Δ θ) f sym i hom,zero,mul_zero,smul_zero]

include soc deg sym cut bound lt in
theorem descends {p : MvPolynomial V K} (hp : p ∈ Δ.reduced θ) : along (Canonical.project Δ θ) f p = 0 := by
  let J : Ideal (MvPolynomial V K) := {
    carrier := {q | (Canonical.project Δ θ) q = 0 ∧ along (Canonical.project Δ θ) f q = 0}
    zero_mem' := ⟨map_zero _,map_zero _⟩
    add_mem' := fun a b => ⟨by rw [map_add,a.1,b.1,zero_add],by rw [map_add,a.2,b.2,zero_add]⟩
    smul_mem' := fun c q h => ⟨by rw [smul_eq_mul,map_mul,h.1,mul_zero],by
      rw [smul_eq_mul,along_mul,h.1,h.2,mul_zero,mul_zero,zero_add]⟩ }
  have le : Δ.reduced θ ≤ J := by
    refine sup_le (Complex.ideal_le ?_) (Ideal.span_le.mpr ?_)
    · intro s hs
      have zero : (Canonical.project Δ θ) (mon K s) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.mem_sup_left (Ideal.subset_span ⟨s,hs.1,rfl⟩))
      have hom : (mon K s).IsHomogeneous s.card := by
        simpa [mon] using IsHomogeneous.prod s X (fun _ => 1) (fun i _ => isHomogeneous_X K i)
      exact ⟨zero,vanish soc f deg sym hom zero (by have := cut s hs; omega)⟩
    rintro _ ⟨i,rfl⟩
    have zero : (Canonical.project Δ θ) (form (θ i)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Submodule.mem_sup_right (Ideal.subset_span (Set.mem_range_self i)))
    exact ⟨zero,vanish soc f deg sym (form_hom (θ i)) zero (by omega)⟩
  exact (le hp).2

include soc deg sym cut bound lt in
theorem prolong [CharZero K] [FiniteDimensional K (Canonical.Ring Δ θ)] :
    ∃ a ∈ (linear Δ θ) ^ k, ∀ i, f i = (vertex Δ θ) i * a := by
  let j := d-(k+1)
  have eq : k+1+j = d := by unfold j; omega
  let t := ((j+1 : ℕ) : K)
  have tn : t ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  let W := (Δ.reduced θ).restrictScalars K
  let L : (Canonical.Ring Δ θ) →ₗ[K] (Canonical.Ring Δ θ) := W.liftQ (along (Canonical.project Δ θ) f)
    (fun p h => LinearMap.mem_ker.mpr (descends soc f deg sym cut bound lt h))
  have lift (p : MvPolynomial V K) : L ((Canonical.project Δ θ) p) = along (Canonical.project Δ θ) f p := rfl
  obtain ⟨a,ha,rep⟩ := soc.represent (i:=k) (j:=j+1) (by omega) (t⁻¹ • tr.comp L)
  refine ⟨a,ha,fun i => sub_eq_zero.mp ?_⟩
  apply soc.separate eq
  · apply Submodule.sub_mem _ (deg i)
    rw [pow_succ' (linear Δ θ) k]
    exact Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self i)) ha
  intro b hb
  rw [← component] at hb
  obtain ⟨p,hp,rfl⟩ := hb
  have bi : (Canonical.project Δ θ) (X i * p) ∈ (linear Δ θ) ^ (j+1) := by
    rw [← component,Nat.add_comm]
    exact ⟨_,(mem_homogeneousSubmodule _ _).mpr
      ((isHomogeneous_X K i).mul ((mem_homogeneousSubmodule _ _).mp hp)),rfl⟩
  have he := rep _ bi
  rw [LinearMap.smul_apply,LinearMap.comp_apply,lift,along_mul,along_X,
    euler (Canonical.project Δ θ) f sym i ((mem_homogeneousSubmodule _ _).mp hp),add_comm (f i * (Canonical.project Δ θ) p),
    ← succ_nsmul,map_nsmul,← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀ tn,map_mul (Canonical.project Δ θ),
    ← mul_assoc,mul_comm a] at he
  rw [sub_mul,map_sub,sub_eq_zero]
  exact he.symm

#print axioms prolong
end KiwiLean.R420
