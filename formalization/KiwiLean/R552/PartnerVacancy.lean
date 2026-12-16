import KiwiLean.R552.PairFamilies

/-!
# Vacancy estimates on a set chosen by the selected partner

The original bound may hold for an arbitrary family of fixed sets.
Disintegration at a vertex and two applications of the one-vertex
deletion inequality control even the set indexed by its random partner.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    {x L : ℝ} {a b : V}

lemma vacancy_mono (hx : 0 ≤ x) {S T : Finset V} (hs : S ⊆ T) :
    vacancyMean G x S ≤ vacancyMean G x T := by
  apply mean_le G hx
  intro M _
  rw [vacancy_eq_card,vacancy_eq_card]
  exact Nat.cast_le.mpr (card_le_card (inter_subset_inter_right hs))

lemma vacancy_after_pair (hx : 0 ≤ x) (S : Finset V) (hab : G.Adj a b) :
    gibbsMean (avoidVertices G {a,b}) x (fun M => vacancyCount S (insert s(a,b) M)) ≤
      vacancyMean G x S + 2 := by
  let T := (S.erase a).erase b
  have ha : a ∉ T := fun h => notMem_erase a S (mem_of_mem_erase h)
  have hb : b ∉ T := notMem_erase b _
  have he (M : State V) : vacancyCount S (insert s(a,b) M) = vacancyCount T M := by
    rw [vacancy_eq_card,vacancy_eq_card,free_insert]
    congr 2
    ext z
    simp only [T,mem_inter,mem_sdiff,mem_erase,Sym2.mem_toFinset,Sym2.mem_iff]
    tauto
  simp_rw [he]
  have h₁ := (abs_le.mp (vacancyMean_one_deletion G hx T hb)).2
  have h₂ := (abs_le.mp (vacancyMean_delete_difference G hx {b} T
    (show a ∉ ({b} : Finset V) from fun h => hab.ne (mem_singleton.mp h)) ha)).2
  change vacancyMean _ _ T ≤ _
  have hm := vacancy_mono G hx (show T ⊆ S from
    (erase_subset _ _).trans (erase_subset _ _))
  linarith only [h₁,h₂,hm,freeProbability_nonneg G hx {b},
    freeProbability_nonneg (avoidVertices G {b}) hx {a}]

def partnerVacancy (T : V → Finset V) (a : V) (M : State V) : ℝ :=
  if a ∈ free M then 0 else vacancyCount (T (mate M a)) M

lemma partner_nonneg (T : V → Finset V) (a : V) (M : State V) :
    0 ≤ partnerVacancy T a M := by
  unfold partnerVacancy
  split
  · exact le_rfl
  · exact vacancy_nonneg _ _

variable [DecidableRel G.Adj]

theorem mean_partner (hx : 0 ≤ x) (hL : 0 ≤ L)
    (T : V → Finset V) (hT : ∀ b, vacancyMean G x (T b) ≤ L) (a : V) :
    gibbsMean G x (partnerVacancy T a) ≤ L + 2 := by
  have h₀ : gibbsMean (avoidVertices G {a}) x (partnerVacancy T a) = 0 := by
    rw [← mean_const (avoidVertices G {a}) hx 0]
    apply gibbsMean_congr
    intro M
    have ha := ((isMatching_avoidVertices G {a} M.1).mp M.2).2 (mem_singleton_self a)
    exact ite_eq_left ha
  have hb (b : V) (h : b ∈ G.neighborFinset a) :
      gibbsMean (avoidVertices G {a,b}) x
        (fun M => partnerVacancy T a (insert s(a,b) M)) ≤ L+2 := by
    have hab := (G.mem_neighborFinset _ _).mp h
    refine le_trans ?_ ((vacancy_after_pair G hx (T b) hab).trans (add_le_add_left (hT b) 2))
    refine mean_le _ hx fun M hM => ?_
    obtain ⟨hm,hf⟩ := (isMatching_avoidVertices G {a,b} M).mp hM
    have hi : Insertable G M s(a,b) := insertable_mk.mpr
      ⟨hab,hf (by simp),hf (by simp)⟩
    have he := mate_of_edge (hi.isMatching hm) (mem_insert_self s(a,b) M)
    unfold partnerVacancy
    rw [he]
    split
    · exact vacancy_nonneg _ _
    · exact le_rfl
  rw [gibbsMean_vertex_split G hx a,h₀,mul_zero,zero_add]
  refine (sum_le_sum (fun b h => mul_le_mul_of_nonneg_left (hb b h)
    (mul_nonneg hx (freeProbability_nonneg G hx {a,b})))).trans ?_
  rw [← sum_mul]
  have hh : (∑ b ∈ G.neighborFinset a, x * freeProbability G x {a,b}) ≤ 1 := by
    linarith only [freeProbability_vertex_split G hx a,freeProbability_nonneg G hx {a}]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (one_mul _)

#print axioms mean_partner
end KiwiLean.R552.High
