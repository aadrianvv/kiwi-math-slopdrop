import KiwiLean.R552.SwitchMean

/-!
# Weighted transport of marked matching configurations

A mark on a matching with one more edge can be paid for by a mark on a
matching with one fewer edge at a single factor of the activity. The
decoder may be arbitrary away from the image of the transformation.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V)

abbrev State (V : Type*) := Finset (Sym2 V)
def configurations : Finset (State V) := by
  classical
  exact univ.filter (IsMatching G)

omit [DecidableEq V] in
@[simp] lemma mem_configurations {M : State V} : M ∈ configurations G ↔ IsMatching G M := by
  classical
  simp [configurations]

lemma gibbs_configurations (x : ℝ) (f : Test V) :
    gibbsMean G x f = (∑ M ∈ configurations G, x^M.card * f M) / matchValue G x := by
  classical
  have hm : ∀ M ∈ configurations G, M.card ∈ range (matchLimit V+1) := by
    intro M hM
    have hh := free_card_add ((mem_configurations G).mp hM)
    rw [mem_range,matchLimit]
    omega
  rw [gibbsMean,← sum_fiberwise_of_maps_to hm]
  apply congrArg (· / matchValue G x)
  refine sum_congr rfl fun t _ => ?_
  have he : (∑ M ∈ (configurations G).filter (fun M => M.card = t), f M) =
      ∑ M : SizedMatching G t, f M.1 :=
    sum_subtype (p := fun M => IsMatching G M ∧ M.card = t) _ (by intro M; simp) _
  rw [← he,mul_sum]
  exact sum_congr rfl fun M hM => by rw [(mem_filter.mp hM).2]

abbrev Marked (V I : Type*) := Σ _M : State V, I

def flags {I : Type*} (A : State V → Finset I) : Finset (Marked V I) :=
  (configurations G).sigma A

lemma marked_mean {I : Type*} (A : State V → Finset I) (x : ℝ) :
    gibbsMean G x (fun M => ((A M).card:ℝ)) =
      (∑ p ∈ flags G A, x^p.1.card) / matchValue G x := by
  rw [gibbs_configurations,flags,sum_sigma]
  simp only [sum_const,nsmul_eq_mul,mul_comm]

theorem marked_transport {I J : Type*} {x : ℝ} (hx : 0 ≤ x)
    (A : State V → Finset I) (B : State V → Finset J)
    (decode : State V → J → Marked V I)
    (step : ∀ M, IsMatching G M → ∀ i ∈ A M,
      ∃ N, IsMatching G N ∧ ∃ j ∈ B N, decode N j = ⟨M,i⟩ ∧ M.card = N.card + 1) :
    gibbsMean G x (fun M => ((A M).card:ℝ)) ≤
      x * gibbsMean G x (fun M => ((B M).card:ℝ)) := by
  classical
  have he (p : ↥(flags G A)) : ∃ r ∈ flags G B,
      decode r.1 r.2 = p.1 ∧ p.1.1.card = r.1.card + 1 := by
    obtain ⟨⟨M,i⟩,hp⟩ := p
    have hh := mem_sigma.mp hp
    obtain ⟨N,hN,j,hj,h1,h2⟩ := step M ((mem_configurations G).mp hh.1) i hh.2
    exact ⟨⟨N,j⟩,mem_sigma.mpr ⟨(mem_configurations G).mpr hN,hj⟩,h1,h2⟩
  choose F hF hdec hcard using he
  have hi : Function.Injective F := by
    intro a b hab
    apply Subtype.ext
    rw [← hdec a,← hdec b,hab]
  rw [marked_mean,marked_mean,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (matchValue_pos G hx).le
  rw [← sum_coe_sort (flags G A),mul_sum]
  refine sum_le_sum_of_injOn F hi.injOn ?_ ?_ (fun _ _ _ => by positivity)
  · exact image_subset_iff.mpr fun p _ => hF p
  · intro p _
    rw [hcard,pow_succ']

#print axioms marked_transport
end KiwiLean.R552.High
