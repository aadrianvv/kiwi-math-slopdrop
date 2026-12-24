module

public import KiwiLean.R420.ShellSpan

public section

/-! # Triangularity of the complementary restriction pairings -/

noncomputable section
namespace KiwiLean.R420.Shell
open Module P26a.FaceRing P26a.FaceRing.Canonical
set_option autoImplicit false

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ}
    {Δ : Complex V} {θ : Fin d → V → ℝ}
    (S : Shell Δ d) (interp : Interpolates Δ θ)

local notation "F" => Facet Δ d
local notation "A" => Canonical.Ring Δ θ
local notation "U" => linear Δ θ
local notation "m" => square Δ θ

theorem upper {s t : F} (ne : s ≠ t) (le : S.height s ≤ S.height t) :
    m (S.R s) * m (S.C t) = 0 := by
  have bad : ¬ Δ.face (S.R s ∪ S.C t) := fun h => (S.ordered h ne).not_ge le
  have z : m (S.R s ∪ S.C t) = 0 := nonface_zero bad
  rw [square] at z
  rw [square,square,← Finset.prod_union_inter,z,zero_mul]

theorem diagonal (s : F) : m (S.R s) * m (S.C s) = m s.val := by
  rw [mul_comm,square,square,square,C,Finset.prod_sdiff (S.sub s)]

include S interp
theorem facet_ne (nz : U ^ d ≠ ⊥) (s : F) : m s.val ≠ 0 := by
  intro eq
  obtain ⟨t,ht⟩ := S.bottom
  have zero : m t.val = 0 := S.descend (closed interp ⊥) (s:=s) eq ht
  have h := S.top_span interp ht
  rw [zero,Submodule.span_zero_singleton] at h
  exact nz (bot_unique h)

theorem lower (nz : U ^ d ≠ ⊥) (k : ℕ) (hk : k < d) (x : A) (hx : x ∈ U ^ k)
    (ann : ∀ u ∈ U, u*x = 0) : x = 0 := by
  classical
  by_contra ne
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ((S.span interp k) hx)
  let I := Finset.univ.filter fun s : F => (S.R s).card = k ∧ c s ≠ 0
  have pos : I.Nonempty := by
    by_contra empty
    apply ne
    rw [← hc]
    apply Finset.sum_eq_zero
    intro s _
    rw [gen]
    split
    · rename_i h
      by_cases eq : c s = 0
      · rw [eq,zero_smul]
      exact (empty ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,eq⟩⟩).elim
    rw [smul_zero]
  obtain ⟨s,hs,high⟩ := Finset.exists_max_image I S.height pos
  obtain ⟨size,nonzero⟩ := (Finset.mem_filter.mp hs).2
  have dim := S.dual s
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (S.C s).card by omega)
  have z : x * m (S.C s) = 0 := by
    rw [square,← Finset.mul_prod_erase _ _ hv,← mul_assoc,mul_comm x,
      ann _ (Submodule.subset_span (Set.mem_range_self v)),zero_mul]
  rw [← hc,Finset.sum_mul,Finset.sum_eq_single s] at z
  · rw [gen,ite_eq_left size,smul_mul_assoc,S.diagonal] at z
    exact smul_ne_zero nonzero (S.facet_ne interp nz s) z
  · intro t _ diff
    rw [smul_mul_assoc,gen]
    split
    · rename_i h
      by_cases eq : c t = 0
      · rw [eq,zero_smul]
      have le := high t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,eq⟩)
      rw [S.upper diff le,smul_zero]
    rw [zero_mul,smul_zero]
  simp

theorem duality (nz : U ^ d ≠ ⊥) : ∃ tr : A →ₗ[ℝ] ℝ, Socle U d tr := by
  obtain ⟨s,hs⟩ := S.bottom
  obtain ⟨π,hπ⟩ := projection Δ θ d
  obtain ⟨f,hn,_⟩ := Submodule.exists_le_ker_of_notMem
    (K:=ℝ) (p:=(⊥ : Submodule ℝ A)) (S.facet_ne interp nz s)
  refine ⟨f.comp π,S.lower interp nz,?_,?_⟩
  · intro a ha test
    rw [LinearMap.comp_apply,hπ d a ha,ite_eq_left rfl] at test
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (S.top_span interp hs ha)
    rw [map_smul,smul_eq_mul] at test
    rw [(mul_eq_zero.mp test).resolve_right hn,zero_smul]
  intro k hk a ha
  rw [LinearMap.comp_apply,hπ _ _ ha,ite_eq_right hk.ne',map_zero]

#print axioms duality
end KiwiLean.R420.Shell
