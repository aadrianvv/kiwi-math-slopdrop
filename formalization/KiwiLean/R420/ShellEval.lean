module

public import KiwiLean.R420.ShellDual

public section

/-! # Witnessing the top class by interpolation on one fiber

Evaluate the unreduced face ring on one point of every coordinate
facet. When the points have the same parameter values, evaluation of
a homogeneous polynomial in the reduction ideal contributes only
lower-degree evaluations. Thus if the top class vanished, evaluations
of fewer than one restriction monomial per facet would have to span
all the functions on the facets.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d : ℕ}

structure Samples (Δ : Complex V) (θ : Fin d → V → ℝ) where
  w : Facet Δ d → V → ℝ
  u : Fin d → ℝ
  support : ∀ s i, w s i ≠ 0 ↔ i ∈ s.val
  rows : ∀ s j, ∑ i, θ j i * w s i = u j

namespace Samples
variable {Δ : Complex V} {θ : Fin d → V → ℝ}
    (P : Samples Δ θ) {k : ℕ}
local notation "F" => Facet Δ d
local notation "U" => linear Δ θ
local notation "M" => MvPolynomial V ℝ

@[expose] def values : M →ₗ[ℝ] (F → ℝ) where
  toFun p s := aeval (P.w s) p
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_smul' _ _ := funext fun _ => map_smul _ _ _

theorem mon_apply (s : F) (t : Finset V) :
    P.values (mon ℝ t) s = ∏ i ∈ t, P.w s i := by
  change aeval (P.w s) (mon ℝ t) = _
  simp [mon]

theorem full (L : Submodule ℝ (F → ℝ)) (all : ∀ s : F, P.values (mon ℝ s.val) ∈ L) :
    L = ⊤ := by
  classical
  rw [← top_le_iff,← (Pi.basisFun ℝ F).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨s,rfl⟩
  let c := ∏ i ∈ s.val, P.w s i
  have ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi => (P.support s i).mpr hi
  suffices (Pi.basisFun ℝ F) s = c⁻¹ • P.values (mon ℝ s.val) from
    this.symm ▸ L.smul_mem _ (all s)
  ext t
  rw [Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,mon_apply]
  by_cases eq : s = t
  · subst t
    rw [Pi.single_eq_same]
    exact (inv_mul_cancel₀ ne).symm
  have sub : ¬ s.val ⊆ t.val := fun h =>
    eq (Subtype.ext (Finset.eq_of_subset_of_card_le h (t.property.2.trans s.property.2.symm).le))
  obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
  rw [Pi.single_eq_of_ne (Ne.symm eq),
    Finset.prod_eq_zero hi (not_ne_iff.mp (mt (P.support t i).mp miss)),mul_zero]

theorem ideal {p : M} (hp : p ∈ Δ.ideal ℝ) : P.values p = 0 := by
  funext s
  suffices Δ.ideal ℝ ≤ RingHom.ker (aeval (R:=ℝ) (P.w s)) from RingHom.mem_ker.mp (this hp)
  apply Complex.ideal_le
  intro t bad
  have sub : ¬ t ⊆ s.val := fun h => bad.1 (Δ.down h s.property.1)
  obtain ⟨i,hi,miss⟩ := Finset.not_subset.mp sub
  apply RingHom.mem_ker.mpr
  change P.values (mon ℝ t) s = 0
  rw [mon_apply]
  exact Finset.prod_eq_zero hi (not_ne_iff.mp (mt (P.support s i).mp miss))

theorem param (p : M) (j : Fin d) : P.values (p * form (θ j)) = P.u j • P.values p := by
  ext s
  change aeval (P.w s) (p * form (θ j)) = P.u j * aeval (P.w s) p
  simp only [map_mul,form,map_sum,map_smul,aeval_X,smul_eq_mul,P.rows]
  rw [mul_comm]

private theorem piece (b : V → ℝ) (p : M) :
    homogeneousComponent k (p * form b) =
      if k = 0 then 0 else homogeneousComponent (k-1) p * form b := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [add_mul,map_add,hp,hq,map_add,add_mul]
    split <;> simp
  | monomial n c =>
    have hn := isHomogeneous_monomial (d:=n) c rfl
    rw [homogeneousComponent_of_mem (hn.mul (form_hom _)),homogeneousComponent_of_mem hn]
    split_ifs <;> first | rfl | omega | rw [zero_mul]

variable [DecidableEq V] {L : Submodule ℝ (Facet Δ d → ℝ)}
theorem reduce (lower : ∀ i < k, ∀ b : M, b.IsHomogeneous i → P.values b ∈ L)
    {p : M} (hom : p.IsHomogeneous k) (hp : p ∈ Δ.reduced θ) : P.values p ∈ L := by
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hp
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).mp hb
  have mem : homogeneousComponent k a ∈ Δ.ideal ℝ := by
    rw [← Stars.ideal_empty] at ha ⊢
    exact Stars.graded _ _ ha _
  rw [← homogeneousComponent_eq_self hom,map_add,map_add,P.ideal mem,zero_add,map_sum,map_sum]
  apply L.sum_mem
  intro j _
  rw [smul_eq_mul,piece]
  split
  · rw [map_zero]; exact L.zero_mem
  rw [P.param]
  exact L.smul_mem _ (lower _ (by omega) _ ((mem_homogeneousSubmodule _ _).mp
    (homogeneousComponent_mem _ _)))

variable (S : Shell Δ d) (interp : Interpolates Δ θ)

@[expose] def columns (s : F) : F → ℝ :=
  if (S.R s).card = d then 0 else P.values (mon ℝ (S.R s))

omit [Fintype V] [DecidableEq V] in
private theorem homogeneous (s : Finset V) : (mon ℝ s).IsHomogeneous s.card := by
  have h := IsHomogeneous.prod s X (fun _ => 1) (fun v _ => isHomogeneous_X ℝ v)
  simp at h
  exact h

include interp in
private theorem span (zero : U ^ d = ⊥) (le : k ≤ d) (p : M) (hp : p.IsHomogeneous k) :
    P.values p ∈ Submodule.span ℝ (Set.range (P.columns S)) := by
  classical
  let L := Submodule.span ℝ (Set.range (P.columns S))
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    have lower (i) (hi : i < k) : ∀ b : M, b.IsHomogeneous i → P.values b ∈ L :=
      ih i hi (hi.le.trans le)
    have mem : Canonical.project Δ θ p ∈ U ^ k := by
      rw [← component]
      exact ⟨_,(mem_homogeneousSubmodule _ _).mpr hp,rfl⟩
    by_cases eq : k = d
    · apply P.reduce lower hp
      rw [eq,zero] at mem
      exact Ideal.Quotient.eq_zero_iff_mem.mp mem
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((S.span interp k) mem)
    let g (s : F) : M := if (S.R s).card = k then mon ℝ (S.R s) else 0
    let q := ∑ s, c s • g s
    have hq : q.IsHomogeneous k := by
      apply (mem_homogeneousSubmodule _ _).mp
      apply Submodule.sum_mem
      intro s _
      apply Submodule.smul_mem
      unfold g
      split
      · rename_i h
        rw [← h]
        exact (mem_homogeneousSubmodule _ _).mpr (homogeneous _)
      exact Submodule.zero_mem _
    have gen (s : F) : Canonical.project Δ θ (g s) = S.gen θ k s := by
      unfold g Shell.gen
      split
      · rw [mon,map_prod]; rfl
      rw [map_zero]
    have rel : p-q ∈ Δ.reduced θ := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Canonical.project Δ θ (p-q) = 0
      unfold q
      simp only [map_sub,map_sum,map_smul,gen,hc,sub_self]
    have val := P.reduce lower (hp.sub hq) rel
    rw [map_sub] at val
    apply (Submodule.sub_mem_iff_left _ _).mp val
    unfold q
    rw [map_sum]
    apply L.sum_mem
    intro s _
    rw [map_smul]
    apply L.smul_mem
    unfold g
    split
    · rename_i h
      have t : P.columns S s ∈ L := Submodule.subset_span (Set.mem_range_self _)
      rwa [columns,ite_eq_right (h ▸ eq)] at t
    rw [map_zero]
    exact L.zero_mem

include interp S P in
theorem nonzero : U ^ d ≠ ⊥ := by
  classical
  intro zero
  have full := P.full (Submodule.span ℝ (Set.range (P.columns S))) (fun s =>
    P.span S interp zero s.property.2.le _ (homogeneous s.val))
  have indep : LinearIndependent ℝ (P.columns S) := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,full,finrank_top,finrank_pi]
  obtain ⟨s,hs⟩ := S.bottom
  apply indep.ne_zero s
  rw [columns,ite_eq_left (hs ▸ s.property.2)]

theorem socle (P : Samples Δ θ) (S : Shell Δ d) (interp : Interpolates Δ θ) :
    ∃ tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ, Socle U d tr :=
  S.duality interp (P.nonzero S interp)

#print axioms socle
end Samples
end KiwiLean.R420
