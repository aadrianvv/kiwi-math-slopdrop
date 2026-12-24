import KiwiLean.R552.Opposite

/-!
# Counting the majority classes

The regular vertices partition exactly into the classes. The
complement is the exceptional set, counted without multiplicity.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Rounding
open Switch

variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ}

lemma regular_and_exceptional (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (regularSet G d).card + (exceptions G d).card = Fintype.card V := by
  rw [regularSet,exceptions,card_filter_add_card_filter_not,card_univ]

namespace Small
variable (h : Small G d)
include h

lemma class_fiber {C : Finset V} (hc : C ∈ classes G d) :
    (regularSet G d).filter (fun a => group G d a = C) = C := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hc
  have hb' := (mem_regularSet G).mp hb
  ext a
  rw [mem_filter,mem_regularSet,mem_group]
  exact ⟨fun ⟨ha,he⟩ => ⟨(h.group_eq_iff hb' ha).mp he.symm,ha⟩,
    fun ⟨he,ha⟩ => ⟨ha,((h.group_eq_iff hb' ha).mpr he).symm⟩⟩

lemma all_classes (f : Finset V → ℝ) :
    (∑ a ∈ regularSet G d, f (group G d a)) = ∑ C ∈ classes G d, C.card * f C := by
  have hm : ∀ a ∈ regularSet G d, group G d a ∈ classes G d :=
    fun a ha => mem_image.mpr ⟨a,ha,rfl⟩
  rw [← sum_fiberwise_of_maps_to' hm f]
  exact sum_congr rfl fun C hC => by rw [h.class_fiber hC,sum_const,nsmul_eq_mul]

lemma total_vertices : (∑ C ∈ classes G d, C.card) + (exceptions G d).card = Fintype.card V := by
  have he := h.all_classes (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← Nat.cast_sum] at he
  rw [← (Nat.cast_injective he),regular_and_exceptional]

lemma class_large {C : Finset V} (hc : C ∈ classes G d) : (d:ℝ) ≤ 2 * C.card := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
  exact h.group_size ((mem_regularSet G).mp ha)

lemma unique_class {C D : Finset V} (hC : C ∈ classes G d) (hD : D ∈ classes G d)
    {a : V} (ha : a ∈ C) (ha' : a ∈ D) : C = D := by
  rw [← h.class_fiber hC] at ha
  rw [← h.class_fiber hD] at ha'
  exact (mem_filter.mp ha).2.symm.trans (mem_filter.mp ha').2

#print axioms total_vertices
#print axioms unique_class
end Small
end KiwiLean.R552.Rounding
