import KiwiLean.R552.ExposureBijection

/-!
# Bad vertices and the size of an exposure

A vertex is marked bad if more than r reference edges incident with it
are missing. If the total number of missing edges is at most r² there
are at most 2r bad vertices. In a retained pattern at most 3r edges are
exposed and the residual cells lose at most 8r vertices in total.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile

open Sparse
variable {V : Type*} [DecidableEq V] [Fintype V] (G H : SimpleGraph V)

def failures (v : V) := (additions H G).filter fun e => v ∈ e

def bad (r : ℕ) := univ.filter fun v => r < (failures G H v).card

lemma failures_sum : (∑ v, (failures G H v).card) = 2 * (additions H G).card := by
  simp only [failures,card_filter]
  rw [sum_comm,mul_comm]
  apply sum_const_nat
  intro e he
  rw [← card_filter]
  have hx : (univ.filter fun v : V => v ∈ e) = e.toFinset := by ext; simp
  rw [hx,e.card_toFinset_of_not_isDiag (H.not_isDiag_of_mem_edgeSet (mem_additions.mp he).1)]

variable {G H} {r : ℕ}

lemma bad_small (hr : (additions H G).card ≤ r^2) : (bad G H r).card ≤ 2*r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos r)
  calc
    _ = ∑ _v ∈ bad G H r, (r+1) := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ v ∈ bad G H r, (failures G H v).card := by
      apply sum_le_sum; intro v hv; exact (mem_filter.mp hv).2
    _ ≤ ∑ v, (failures G H v).card :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := failures_sum G H
    _ ≤ _ := by nlinarith

lemma few_missed {U : Type*} {x : V} (hx : x ∉ bad G H r) (f : U → V)
    (hi : Function.Injective f) (hn : ∀ a, H.Adj x (f a)) :
    Nat.card {a // ¬ (G ⊓ H).Adj x (f a)} ≤ r := by
  let g (a : {a // ¬ (G ⊓ H).Adj x (f a)}) : ↥(failures G H x) :=
    ⟨s(x,f a),mem_filter.mpr ⟨mem_additions.mpr
      ⟨hn a,fun he => a.property ⟨he,hn a⟩⟩,Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
  have hg : Function.Injective g := by
    intro a b he
    have hu : s(x,f a) = s(x,f b) := congrArg Subtype.val he
    apply Subtype.ext
    apply hi
    rcases Sym2.eq_iff.mp hu with h | h
    · exact h.2
    · exact h.2.trans h.1
  refine le_trans (Nat.card_le_card_of_injective g hg) ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  exact Nat.le_of_not_gt (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))

variable {F : Finset (Sym2 V)}

lemma touched_count (hF : IsMatching G F) (A : Finset V) :
    (touches A ∩ F).card ≤ A.card := by
  have he (e : ↥(touches A ∩ F)) : ∃ v : ↥A, v.val ∈ e.val := by
    obtain ⟨x,hx,hxe⟩ := (mem_touches A).mp (mem_inter.mp e.2).1
    exact ⟨⟨x,hx⟩,hxe⟩
  let f (e : ↥(touches A ∩ F)) := (he e).choose
  have hi : Function.Injective f := by
    intro e e' hh
    have h1 : (f e).val ∈ e.val := (he e).choose_spec
    have h2 : (f e').val ∈ e'.val := (he e').choose_spec
    rw [hh] at h1
    exact Subtype.ext (hF.eq_of_incident (mem_inter.mp e.2).2 (mem_inter.mp e'.2).2 h1 h2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hi

def candidates (G H : SimpleGraph V) (r : ℕ) :=
  exposed G (visible G H (bad G H r)) (additions G H) r

lemma candidate_size (hr : (additions H G).card ≤ r^2) (hF : F ∈ candidates G H r) :
    F.card ≤ 3*r := by
  obtain ⟨hs,hm,hc⟩ := (mem_exposed G).mp hF
  have he : F ⊆ (additions G H ∩ F) ∪ (touches (bad G H r) ∩ F) := by
    intro e he
    rcases mem_union.mp (hs he) with h | h
    · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨h,he⟩))
    · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨h,he⟩))
  exact le_trans ((card_le_card he).trans (card_union_le _ _))
    (by have := (touched_count hm _).trans (bad_small hr); omega)

lemma remaining_bounds (hr : (additions H G).card ≤ r^2) (hF : F ∈ candidates G H r) :
    (remaining (bad G H r) F).card + 2*F.card ≤ Fintype.card V ∧
    Fintype.card V ≤ (remaining (bad G H r) F).card + 8*r := by
  have he := free_card_add ((mem_exposed G).mp hF).2.1
  have ht := card_sdiff_add_card_inter (free F) (bad G H r)
  have hc := (card_le_card (inter_subset_right (s₁ := free F))).trans (bad_small hr)
  have hf := candidate_size hr hF
  unfold remaining
  omega

#print axioms few_missed
#print axioms remaining_bounds
end KiwiLean.R552.Profile
