import KiwiLean.R552.SwitchLink
import KiwiLean.R552.VacancyDeletion

/-!
# Weighted two-edge switches with variable inverse neighborhoods

A possible output records an ordered edge and the two newly released
vertices, each restricted to its own allowed set. The cap below can be
enforced at the input by checking one free degree before the switch.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {M : State V} {a x : V}

abbrev Route (V : Type*) := Σ _p : V × V, V × V

def routes (T : Finset (V × V)) (P Q : V → Finset V) : Finset (Route V) :=
  T.sigma fun p => P p.1 ×ˢ Q p.2

omit [DecidableEq V] [Fintype V] in
lemma card_routes (T : Finset (V × V)) (P Q : V → Finset V) :
    (routes T P Q).card = ∑ p ∈ T, (P p.1).card * (Q p.2).card := by
  simp only [routes,card_sigma,card_product]

def decode (N : State V) (r : Route V) : Marked V (V × V) :=
  ⟨restore N r.1.1 r.1.2 r.2.1 r.2.2,r.1⟩

theorem link_transport {y : ℝ} (hy : 0 ≤ y)
    (A T : State V → Finset (V × V)) (P Q : State V → V → Finset V)
    (step : ∀ M, IsMatching G M → ∀ p ∈ A M,
      CanLink G M p.1 p.2 ∧ p ∈ T (link M p.1 p.2) ∧
        mate M p.1 ∈ P (link M p.1 p.2) p.1 ∧ mate M p.2 ∈ Q (link M p.1 p.2) p.2) :
    gibbsMean G y (fun M => ((A M).card:ℝ)) ≤
      y * gibbsMean G y (fun N => ((routes (T N) (P N) (Q N)).card:ℝ)) := by
  refine marked_transport G hy A (fun N => routes (T N) (P N) (Q N)) decode ?_
  intro M hM p hp
  obtain ⟨h,ht,hb,hc⟩ := step M hM p hp
  refine ⟨link M p.1 p.2,h.valid hM,⟨p,mate M p.1,mate M p.2⟩,
    mem_sigma.mpr ⟨ht,mem_product.mpr ⟨hb,hc⟩⟩,?_,h.card hM⟩
  simp only [decode,h.restore_eq]

lemma vacancy_eq_card (S : Finset V) (M : State V) :
    vacancyCount S M = ((S ∩ free M).card : ℝ) := by
  simp only [vacancyCount,freeTest_singleton,sum_boole,filter_mem_eq_inter]

lemma CanLink.vacancy_bound (h : CanLink G M a x) (hM : IsMatching G M) (S : Finset V) :
    vacancyCount S (link M a x) ≤ vacancyCount S M + 2 := by
  have he : S ∩ free (link M a x) ⊆ insert (mate M a) (insert (mate M x) (S ∩ free M)) := by
    rw [h.free_after hM]
    intro w hw
    simp only [mem_insert,mem_inter] at hw ⊢
    tauto
  have hu := card_le_card he
  have h1 := card_insert_le (mate M a) (insert (mate M x) (S ∩ free M))
  have h2 := card_insert_le (mate M x) (S ∩ free M)
  rw [vacancy_eq_card,vacancy_eq_card]
  exact_mod_cast (show (S ∩ free (link M a x)).card ≤ (S ∩ free M).card + 2 by omega)

variable [DecidableRel G.Adj]

lemma degree_eq_vacancy (G : SimpleGraph V) [DecidableRel G.Adj] (M : State V) (v : V) :
    (freeDegree G M v : ℝ) = vacancyCount (G.neighborFinset v) M := by
  rw [vacancy_eq_card,freeDegree]
  congr 2
  ext w
  simp [and_comm]

def capped (G : SimpleGraph V) [DecidableRel G.Adj] (K : ℝ) (M : State V) (v : V) :=
  if (freeDegree G M v:ℝ) ≤ K+2 then freeNeighbors G M v else ∅

lemma capped_le {K : ℝ} (hk : 0 ≤ K) (M : State V) (v : V) :
    ((capped G K M v).card : ℝ) ≤ K+2 := by
  unfold capped
  split
  · assumption
  · simp only [card_empty,Nat.cast_zero]; linarith

lemma CanLink.mate_capped (h : CanLink G M a x) (hM : IsMatching G M) {K : ℝ}
    (v : V) (hv : v = a ∨ v = x) (hk : (freeDegree G M v : ℝ) ≤ K) :
    mate M v ∈ capped G K (link M a x) v := by
  have he : (freeDegree G (link M a x) v:ℝ) ≤ K+2 := by
    rw [degree_eq_vacancy] at hk ⊢
    exact (h.vacancy_bound hM _).trans (by linarith)
  rw [capped,ite_eq_left he,mem_freeNeighbors,h.free_after hM]
  rcases hv with rfl | rfl
  · exact ⟨mem_insert_self _ _,mate_adj hM h.2.1⟩
  · exact ⟨mem_insert_of_mem (mem_insert_self _ _),mate_adj hM h.2.2.1⟩

#print axioms link_transport
#print axioms CanLink.mate_capped
end KiwiLean.R552.High
