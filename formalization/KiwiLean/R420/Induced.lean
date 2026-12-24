module

public import KiwiLean.R420.Prolong
public import KiwiLean.R420.SliceDual

public section

/-! # The ring of the induced complex

Killing all variables outside an induced complex gives its face ring
with the restricted parameters. The kernel consists of combinations
of the killed variables, even after imposing the parameters.
-/
noncomputable section
namespace KiwiLean.R420.Section
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

variable {V W K : Type*} [Field K] {d e r : ℕ}
    (Δ : Complex V) (ι : W ↪ V)

@[expose] def induced : Complex W where
  face s := Δ.face (s.map ι)
  empty := by simpa using Δ.empty
  vertex i := by simpa using Δ.vertex (ι i)
  down h := Δ.down (Finset.map_subset_map.mpr h)

variable {Δ}

theorem bounded (cut : Bounded Δ r) : Bounded (induced Δ ι) r := by
  intro s h
  have m : Δ.Missing (s.map ι) := by
    refine ⟨h.1,fun t ht => ?_⟩
    obtain ⟨u,_,rfl⟩ := Finset.subset_map_iff.mp ht.1
    exact h.2 u (Finset.map_ssubset_map.mp ht)
  simpa using cut _ m

variable [Fintype W]

@[expose] def kill : MvPolynomial V K →ₐ[K] MvPolynomial W K := by
  classical
  exact aeval fun i => ∑ j : W, if ι j = i then X j else 0

private theorem kill_in (i : W) :
    kill ι (X (ι i) : MvPolynomial V K) = X i := by
  classical
  simp [kill,ι.injective.eq_iff]

private theorem kill_out (i : V) (hi : i ∉ Set.range ι) :
    kill ι (X i : MvPolynomial V K) = 0 := by
  classical
  have ne (j) : ι j ≠ i := fun e => hi ⟨_,e⟩
  simp [kill,ne]

variable [Fintype V]

private theorem kill_form (a : V → K) : kill ι (form a) = form (a ∘ ι) := by
  classical
  simp only [form,kill,map_sum,map_smul,aeval_X,Finset.smul_sum]
  rw [Finset.sum_comm]
  simp [smul_ite]

private theorem reduce {A : Type*} [CommRing A] [Algebra K A]
    {θ : Fin d → V → K} (f : MvPolynomial V K →ₐ[K] A) (x : A)
    (nf : ∀ s, ¬ Δ.face s → x * f (mon K s) = 0)
    (param : ∀ i, x * f (form (θ i)) = 0) : ∀ p ∈ Δ.reduced θ, x * f p = 0 := by
  let I : Ideal (MvPolynomial V K) := {
    carrier := {p | x * f p = 0}
    zero_mem' := by simp
    add_mem' := by
      intro p q hp hq
      change x * f (p+q) = 0
      rw [map_add,mul_add,show x * f p = 0 from hp,show x * f q = 0 from hq,add_zero]
    smul_mem' := by
      intro p q hq
      change x * f (p*q) = 0
      rw [map_mul,mul_left_comm,show x * f q = 0 from hq,mul_zero] }
  have le : Δ.reduced θ ≤ I := by
    refine sup_le (Δ.ideal_le (fun s h => nf _ h.1)) (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact param i
  exact fun _ hp => le hp

variable {ι} {θ : Fin d → V → K} {φ : Fin e → W → K}

@[expose] def Rows (ι : W ↪ V) (θ : Fin d → V → K) (φ : Fin e → W → K) : Prop :=
  (Submodule.span K (Set.range θ)).map (LinearMap.funLeft K K ι) =
    Submodule.span K (Set.range φ)

namespace Rows

variable (Δ) (m : Rows ι θ φ)
local notation "A" => Canonical.Ring Δ θ
local notation "D" => induced Δ ι
local notation "R" => Canonical.Ring D φ
local notation "P" => Canonical.project Δ θ
local notation "Q" => Canonical.project D φ

include m in
theorem relation : ∀ p ∈ Δ.reduced θ, ((Q).comp (kill ι)) p = 0 := by
  suffices ∀ p ∈ Δ.reduced θ, 1 * ((Q).comp (kill ι)) p = 0 by simpa using this
  apply reduce
  · intro s hs
    rw [one_mul,AlgHom.comp_apply]
    by_cases sub : s ⊆ Finset.univ.map ι
    · obtain ⟨t,_,rfl⟩ := Finset.subset_map_iff.mp sub
      rw [mon,Finset.prod_map,map_prod]
      simp only [kill_in]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (show (D).ideal K ≤ (D).reduced φ from le_sup_left)
        (Ideal.subset_span (show mon K t ∈ {p | ∃ s, ¬ (D).face s ∧ p = mon K s} from ⟨t,hs,rfl⟩))
    obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
    have ne : i ∉ Set.range ι := by
      rintro ⟨j,rfl⟩
      exact miss (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    rw [mon,map_prod,Finset.prod_eq_zero hi (kill_out ι i ne),map_zero]
  intro i
  rw [one_mul,AlgHom.comp_apply,kill_form]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [form_mem_iff,← show _ = Submodule.span K (Set.range φ) from m]
  exact ⟨_,Submodule.subset_span (Set.mem_range_self i),rfl⟩

@[expose] def restrictRing (m : Rows ι θ φ) : A →ₐ[K] R :=
  Ideal.Quotient.liftₐ _ ((Q).comp (kill ι)) (m.relation Δ)

theorem restrict_project (p : MvPolynomial V K) : m.restrictRing Δ (P p) = Q (kill ι p) := rfl

theorem restrict_in (i : W) : m.restrictRing Δ (vertex Δ θ (ι i)) = vertex D φ i := by
  rw [vertex,m.restrict_project,kill_in]
  rfl

theorem restrict_out {i : V} (hi : i ∉ Set.range ι) :
    m.restrictRing Δ (vertex Δ θ i) = 0 := by
  rw [vertex,m.restrict_project,kill_out _ _ hi,map_zero]

theorem onto : (linear Δ θ).map (m.restrictRing Δ).toLinearMap = linear D φ := by
  rw [linear,Submodule.map_span,← Set.range_comp]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change m.restrictRing Δ (vertex Δ θ i) ∈ linear D φ
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hi
      rw [m.restrict_in]
      exact Submodule.subset_span (Set.mem_range_self j)
    rw [m.restrict_out _ hi]
    exact Submodule.zero_mem _
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact Submodule.subset_span ⟨ι i,m.restrict_in _ i⟩

variable {x : Canonical.Ring Δ θ} (ann : ∀ i ∉ Set.range ι, vertex Δ θ i * x = 0)
include ann

private theorem factor (p : MvPolynomial V K) :
    x * P (rename ι (kill ι p)) = x * P p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,mul_add,mul_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,← mul_assoc,hp,mul_assoc]
    by_cases hi : i ∈ Set.range ι
    · obtain ⟨j,rfl⟩ := hi
      rw [kill_in,rename_X]
    rw [kill_out _ _ hi,map_zero,map_zero,mul_zero,mul_zero,mul_left_comm x,
      mul_comm x,show P (X i)*x = 0 from ann _ hi,mul_zero]

theorem annihilate (a : A) (ha : m.restrictRing Δ a = 0) : a*x = 0 := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Δ.reduced θ) a
  change m.restrictRing Δ (P p) = 0 at ha
  rw [m.restrict_project] at ha
  have hp : kill ι p ∈ (D).reduced φ := Ideal.Quotient.eq_zero_iff_mem.mp ha
  change P p * x = 0
  rw [mul_comm,← factor Δ ann]
  apply reduce ((P).comp (rename ι)) x _ _ _ hp
  · intro s hs
    rw [AlgHom.comp_apply,mon,map_prod]
    simp only [rename_X]
    suffices P (mon K (s.map ι)) = 0 by
      rw [mon,Finset.prod_map] at this
      rw [this,mul_zero]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (show Δ.ideal K ≤ Δ.reduced θ from le_sup_left)
      (Ideal.subset_span (show mon K (s.map ι) ∈ {p | ∃ t, ¬ Δ.face t ∧ p = mon K t} from
        ⟨_,hs,rfl⟩))
  intro i
  have hi : φ i ∈ Submodule.span K (Set.range φ) :=
    Submodule.subset_span (Set.mem_range_self i)
  rw [← show _ = Submodule.span K (Set.range φ) from m] at hi
  obtain ⟨b,hb,eq⟩ := hi
  change b ∘ ι = φ i at eq
  have z : P (form b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((form_mem_iff _).mpr hb)
  rw [AlgHom.comp_apply,← eq,← kill_form,factor Δ ann,z,mul_zero]

theorem slice (hx : x ∈ linear Δ θ) (ne : x ≠ 0) :
    Slice (linear Δ θ) (linear D φ) (m.restrictRing Δ) x :=
  ⟨m.onto _,hx,ne,fun a ha => (mul_comm _ _).trans (m.annihilate Δ ann a ha)⟩

#print axioms slice
end Rows
end KiwiLean.R420.Section
