import KiwiLean.R412.ForestMass

/-!
# R412: the forest window load from terminal tours

All anchors with a contributing label belong to a common threefold
ball. The list bound applies to each anchor's fixed tour even when
the actual surviving rooted forest depends on the listed tree.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Threshold

variable {X J I : Type*} [Fintype X] [Fintype I] [Fintype J]
  {G : SimpleGraph X} {o : J → X} {L : I → SimpleGraph X} {R : ℕ} {S : Finset X}
  {W q B : ℝ}

def Tour (G : SimpleGraph X) (a : X) (S : Finset X) (B : ℝ) :=
  ∃ l : List X, (∀ x ∈ S, x ∈ l) ∧ variation G (a::l) ≤ B

theorem TreeList.load [Nonempty I] (H : TreeList G L W) (hg : G.Connected)
    (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hcount : ∀ x, ((covering G o (3*R) x).card:ℝ) ≤ q)
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, G.dist x y ≤ R)
    (ht : ∀ j, Tour G (o j) (localSet G (o j) R S) B) :
    forestLoad G o L R S ≤ q * (1 + W*B) := by
  obtain ⟨x,hx⟩ : ∃ x, ∀ y ∈ S, G.dist x y ≤ R := by
    rcases S.eq_empty_or_nonempty with h|⟨x,hx⟩
    · exact ⟨hg.nonempty.some,by simp [h]⟩
    exact ⟨x,hdiam x hx⟩
  let f (j : J) := (∑ i, ((used G (L i) (o j) R (localSet G (o j) R S)).card:ℝ)) /
    Fintype.card I
  have he (j : J) (hj : j ∉ covering G o (3*R) x) : f j = 0 := by
    unfold f
    apply div_eq_zero_iff.mpr
    left
    refine sum_eq_zero fun i _ => ?_
    suffices he : used G (L i) (o j) R (localSet G (o j) R S) = ∅ by simp [he]
    apply eq_empty_of_forall_notMem
    intro w hu
    obtain ⟨y,hy,_⟩ := mem_used.mp hu
    obtain ⟨hS,hR⟩ := mem_filter.mp hy
    have hh := hx y hS
    rw [SimpleGraph.dist_comm] at hh
    have := hg.dist_triangle (u := o j) (v := y) (w := x)
    exact hj (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  have hc : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [forest_load_eq]
  calc
    _ = ∑ j ∈ covering G o (3*R) x, f j :=
      (sum_subset (subset_univ _) (fun j _ hj => he j hj)).symm
    _ ≤ ∑ _j ∈ covering G o (3*R) x, (1 + W*B) := by
      refine sum_le_sum fun j _ => ?_
      obtain ⟨l,hl,hb'⟩ := ht j
      apply (div_le_iff₀' hc).mpr
      exact (H.path_union hg hl (o j) R).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left hb' hw) _) hc.le)
    _ ≤ q * (1 + W*B) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcount x) (by positivity)

end KiwiLean.R412.Routing
