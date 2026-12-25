module

public import KiwiLean.R420.FacetPivot

public section

/-! # Duality for a centered simplicial polytope

Use the common parameter value to order facets by their normalized
supporting functionals. The sign of a coordinate controls the change
of height when pivoting across the opposite ridge. This constructs a
shelling in both directions and proves the socle theorem without any
homological or Lefschetz assumption.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing P26a.FaceRing.Canonical P26a.Koszul
set_option autoImplicit false

variable {V : Type*} [Fintype V] {d : ℕ} {Δ : Complex V} {θ : Fin d → V → ℝ}
    (p : Boundary Δ (Submodule.span ℝ (Set.range (prepend 1 θ))))
    (z : Centered θ) (rank : finrank ℝ (Submodule.span ℝ (Set.range θ)) = d)

namespace Samples
variable (P : Samples Δ θ)

local notation "F" => Facet Δ d
local notation "H" => Submodule.span ℝ (Set.range θ)

@[expose] def opposite : Samples Δ θ where
  w s i := -P.w s i
  u i := -P.u i
  support s i := by rw [neg_ne_zero]; exact P.support s i
  rows s j := by simp only [mul_neg,Finset.sum_neg_distrib,P.rows]

@[expose] def height (s : F) := ∑ i, P.w s i
@[expose] def negative (s : F) := s.val.filter (fun i => P.w s i < 0)

theorem sub (s : F) : P.negative s ⊆ s.val := Finset.filter_subset _ _

theorem flip [DecidableEq V] (s : F) : P.opposite.negative s = s.val \ P.negative s := by
  ext i
  simp only [negative,opposite,Finset.mem_filter,neg_lt_zero,Finset.mem_sdiff]
  by_cases hi : i ∈ s.val
  · have ne := (P.support s i).mpr hi
    simp [hi,lt_iff_le_and_ne,ne,Ne.symm ne]
  simp [hi]

theorem common (s t : F) {b : V → ℝ} (hb : b ∈ H) :
    ∑ i, b i * P.w s i = ∑ i, b i * P.w t i := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [P.rows,P.rows]
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,a,b]
  | smul c x _ e => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,e]

include p z

theorem high (s t : F) (sub : P.negative s ⊆ t.val) (ne : t ≠ s) :
    P.height t < P.height s := by
  obtain ⟨a,ha,one,lt⟩ := Facet.expose p z t.property.1
  have eq (i : V) : a i * P.w t i = P.w t i := by
    by_cases mem : i ∈ t.val
    · rw [one _ mem,one_mul]
    rw [not_ne_iff.mp (mt (P.support _ _).mp mem),mul_zero]
  have h : P.height t = ∑ i, a i * P.w s i := by
    rw [P.common _ t ha]
    simp only [height,eq]
  rw [h,height]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases mem : i ∈ t.val
    · rw [one _ mem,one_mul]
    have ge : 0 ≤ P.w s i := by
      by_contra! neg
      exact mem (sub (Finset.mem_filter.mpr ⟨(P.support _ _).mp neg.ne,neg⟩))
    exact mul_le_of_le_one_left ge (lt _ mem).le
  have miss : ¬ s.val ⊆ t.val := fun e => ne (Subtype.ext
    (Finset.eq_of_subset_of_card_le e (t.property.2.trans s.property.2.symm).le).symm)
  obtain ⟨i,hi,nt⟩ := Finset.not_subset.mp miss
  have pos := (lt_or_gt_of_ne ((P.support _ _).mpr hi)).resolve_left
    (fun neg => nt (sub (Finset.mem_filter.mpr ⟨hi,neg⟩)))
  exact ⟨_,Finset.mem_univ _,mul_lt_of_lt_one_left pos (lt _ nt)⟩

theorem low [DecidableEq V] (s t : F) (sub : s.val \ P.negative s ⊆ t.val) (ne : t ≠ s) :
    P.height s < P.height t := by
  have h := P.opposite.high p z s t (by rwa [P.flip]) ne
  simpa only [height,opposite,Finset.sum_neg_distrib,neg_lt_neg_iff] using h

variable [DecidableEq V]
include rank

theorem cover {r : Finset V} (fr : Δ.face r) :
    ∃ s : F, P.negative s ⊆ r ∧ r ⊆ s.val := by
  classical
  obtain ⟨t,ht⟩ := Facet.complete p z rank fr
  let I := Finset.univ.filter fun s : F => r ⊆ s.val
  obtain ⟨s,hs,high⟩ := Finset.exists_max_image I P.height
    ⟨t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩
  have rs := (Finset.mem_filter.mp hs).2
  refine ⟨s,?_,rs⟩
  intro i hi
  by_contra miss
  obtain ⟨u,ne,sub⟩ := Facet.across p z s i (P.sub _ hi)
  have incl : s.val \ P.negative s ⊆ u.val := by
    intro j hj
    obtain ⟨js,nj⟩ := Finset.mem_sdiff.mp hj
    exact sub (Finset.mem_erase.mpr ⟨fun e => nj (e ▸ hi),js⟩)
  apply (P.low p z _ _ incl ne).not_ge
  apply high
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun j hj =>
    sub (Finset.mem_erase.mpr ⟨fun e => miss (e ▸ hj),rs hj⟩)⟩

include P in
theorem shell : Nonempty (Shell Δ d) := by
  refine ⟨⟨P.height,P.negative,P.sub,fun _ => P.cover p z rank,?_,
    P.high p z,P.low p z⟩⟩
  intro t ft
  obtain ⟨s,a,b⟩ := P.opposite.cover p z rank ft
  rw [P.flip] at a
  exact ⟨_,a,b⟩

end Samples

include p z in
theorem polytope_socle (full : finrank ℝ (Submodule.span ℝ (Set.range (prepend 1 θ))) = d+1) :
    ∃ tr : Canonical.Ring Δ θ →ₗ[ℝ] ℝ, Socle (linear Δ θ) d tr := by
  classical
  have r := Section.dim full
  have interp := Section.interpolate p z
  obtain ⟨P⟩ := Facet.samples interp r
  obtain ⟨S⟩ := P.shell p z r
  exact P.socle S interp

#print axioms polytope_socle
end KiwiLean.R420
