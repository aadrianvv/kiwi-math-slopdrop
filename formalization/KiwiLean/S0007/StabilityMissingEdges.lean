import KiwiLean.S0007.StabilityConditions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Exact conversion between the directed-slot deficit in the stability
predicate and the literal number of missing edges of the induced clique. -/
namespace KiwiLean.S0007
open Finset Filter
open scoped Topology

noncomputable def missingCliqueEdges {V : Type*} (G : SimpleGraph V) (C : Finset V) : ℕ := by
  classical exact ((G.comap (Function.Embedding.subtype (·∈C)))ᶜ).edgeFinset.card

theorem lostSlots_eq_missing_edges {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    lostSlots G C=C.card+2*missingCliqueEdges G C := by
  classical
  let H : SimpleGraph C := (G.comap (Function.Embedding.subtype (·∈C)))ᶜ
  have deg (x : C) : H.degree x = ∑ y : C, if H.Adj x y then 1 else 0 := by
    rw [←H.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter,Finset.card_filter]
  have split (x y : C) : (if ¬G.Adj x.val y.val then 1 else 0 : ℕ) =
      (if y=x then 1 else 0)+(if H.Adj x y then 1 else 0) := by
    by_cases h : y=x
    · subst y; simp
    · have h' := Ne.symm h
      by_cases a : G.Adj x.val y.val <;> simp [h,H,SimpleGraph.compl_adj,h',a,SimpleGraph.comap_adj]
  have row (x : C) : (C.filter (fun y=>¬G.Adj x.val y)).card = 1+H.degree x := by
    rw [Finset.card_filter,← Finset.sum_coe_sort,deg]
    simp_rw [split,Finset.sum_add_distrib]
    simp
  calc lostSlots G C = ∑ x : C,(C.filter (fun y=>¬G.Adj x.val y)).card := (Finset.sum_coe_sort C _).symm
       _ = ∑ x : C,(1+H.degree x) := sum_congr rfl (fun x _ => row x)
       _ = _ := by rw [sum_add_distrib,H.sum_degrees_eq_twice_card_edges]; simp [H,missingCliqueEdges]

/-- The diagonal convention is immaterial for *any* choice of vertex
sets on a growing finite graph, even before imposing the size limits. -/
theorem negligible_slots_iff_missing_edges {V : ℕ→Type*} [∀ i,Fintype (V i)] [∀ i,Nonempty (V i)]
    (G : (i : ℕ)→SimpleGraph (V i)) (C : (i : ℕ)→Finset (V i))
    (orderInf : Tendsto (fun i => Fintype.card (V i)) atTop atTop) :
    Tendsto (fun i => (lostSlots (G i) (C i):ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0) ↔
    Tendsto (fun i => (missingCliqueEdges (G i) (C i):ℝ)/(Fintype.card (V i):ℝ)^2) atTop (𝓝 0) := by
  let n (i : ℕ) : ℝ := Fintype.card (V i)
  have nh (i : ℕ) : 0<n i := by dsimp only [n]; exact_mod_cast Fintype.card_pos (α:=V i)
  have inv : Tendsto (fun i => (1:ℝ)/n i) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp (show Tendsto n atTop atTop from tendsto_natCast_atTop_atTop.comp orderInf)
  have small : Tendsto (fun i => ((C i).card:ℝ)/(n i)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds inv
    · exact Eventually.of_forall (fun _ => by positivity)
    · apply Eventually.of_forall
      intro i
      have q : ((C i).card:ℝ) ≤ n i := by dsimp only [n]; exact_mod_cast (C i).card_le_univ
      calc ((C i).card:ℝ)/(n i)^2 ≤ n i/(n i)^2 := div_le_div_of_nonneg_right q (sq_nonneg _)
           _ = 1/n i := by field_simp [(nh i).ne']
  have eq (i : ℕ) : (lostSlots (G i) (C i):ℝ)/(n i)^2 = ((C i).card:ℝ)/(n i)^2+2*((missingCliqueEdges (G i) (C i):ℝ)/(n i)^2) := by
    rw [lostSlots_eq_missing_edges]; push_cast; ring
  constructor
  · intro h
    have H := (h.sub small).div_const (2:ℝ)
    have he (i : ℕ) : ((lostSlots (G i) (C i):ℝ)/(n i)^2-((C i).card:ℝ)/(n i)^2)/2=(missingCliqueEdges (G i) (C i):ℝ)/(n i)^2 := by rw [eq]; ring
    simpa only [sub_zero,zero_div] using H.congr he
  · intro h
    have H := small.add (h.const_mul (2:ℝ))
    simpa only [mul_zero,add_zero] using H.congr (fun i => (eq i).symm)

#print axioms lostSlots_eq_missing_edges
#print axioms negligible_slots_iff_missing_edges
end KiwiLean.S0007
