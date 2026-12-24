import KiwiLean.R399.TypeFormulas
import Mathlib.Data.Set.Finite.Basic

/-!
# R399 §2: three proxy vertices per old part, without copying

Choose one representative per part, then repeat twice after removing
all previously chosen vertices. The first proxy tests completeness.
When no second proxy is available the part is a singleton, so on every
nonproxy row the opposite bit follows automatically. The third proxy
tests the old label itself; every part still containing a nonproxy row
has such a proxy.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399

variable {V C : Type*} {P : V → C} {L R T : Finset V}

structure Proxies (P : V → C) (L R T : Finset V) : Prop where
  leftInj : Set.InjOn P ↑L
  midInj : Set.InjOn P ↑R
  tagInj : Set.InjOn P ↑T
  lr : ∀ z ∈ R, z ∉ L
  lt : ∀ z ∈ T, z ∉ L
  rt : ∀ z ∈ T, z ∉ R
  first : ∀ z, ∃ t ∈ L, P t = P z
  second : ∀ z, z ∉ L → ∃ t ∈ R, P t = P z
  third : ∀ z, z ∉ L → z ∉ R → ∃ t ∈ T, P t = P z

namespace Proxies

private theorem one_round (P : V → C) (S : Finset V) :
    ∃ B ⊆ S, Set.InjOn P ↑B ∧ ∀ z ∈ S, ∃ t ∈ B, P t = P z := by
  obtain ⟨B,hB,hi,he⟩ := exists_subset_injOn_image_eq_of_surjOn (f := P)
    (↑S : Set V) (S.image P) (by rw [coe_image]; exact Set.surjOn_image _ _)
  refine ⟨B,hB,hi,?_⟩
  intro z hz
  exact mem_image.mp (show P z ∈ B.image P by rw [he]; exact mem_image_of_mem _ hz)

theorem exists_proxies [Fintype V] (P : V → C) : ∃ L R T, Proxies P L R T := by
  obtain ⟨L,_,hl,h₁⟩ := one_round P univ
  obtain ⟨R,hrl,hr,h₂⟩ := one_round P (univ \ L)
  obtain ⟨T,htlr,ht,h₃⟩ := one_round P (univ \ (L ∪ R))
  refine ⟨L,R,T,hl,hr,ht,fun z hz => (mem_sdiff.mp (hrl hz)).2,
    fun z hz h => (mem_sdiff.mp (htlr hz)).2 (mem_union_left _ h),
    fun z hz h => (mem_sdiff.mp (htlr hz)).2 (mem_union_right _ h),
    fun z => h₁ z (mem_univ _),fun z hz => h₂ z (mem_sdiff.mpr ⟨mem_univ _,hz⟩),?_⟩
  intro z hzl hzr
  exact h₃ z (mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_union.mp h).elim hzl hzr⟩)

theorem size [Fintype V] (h : Proxies P L R T) :
    (L ∪ R ∪ T).card ≤ 3*(labels P).card := by
  have cap (S : Finset V) (hi : Set.InjOn P ↑S) : S.card ≤ (labels P).card :=
    card_le_card_of_injOn P (fun z _ => mem_labels.mpr ⟨z,rfl⟩) hi
  have hl := cap L h.leftInj
  have hr := cap R h.midInj
  have ht := cap T h.tagInj
  have hh := card_union_le L R
  have hh' := card_union_le (L ∪ R) T
  omega

/-- The three possible queries against an old-label proxy. -/
def query (row : V → V → Prop) (P : V → C) (L R T : Finset V) (x z : V) : Prop :=
  (z ∈ L ∧ completeTo row P x (P z) = true) ∨
  (z ∈ R ∧ anticompleteTo row P x (P z) = true) ∨
  (z ∈ T ∧ P x = P z)

variable {row : V → V → Prop} {x y : V}

private theorem full_eq (h : Proxies P L R T)
    (ha : Agree (query row P L R T) (L ∪ R ∪ T) x y) (z : V) :
    completeTo row P x (P z) = completeTo row P y (P z) := by
  obtain ⟨t,ht,he⟩ := h.first z
  have hr : t ∉ R := fun hh => h.lr t hh ht
  have ht' : t ∉ T := fun hh => h.lt t hh ht
  have hh := ha t (mem_union_left _ (mem_union_left _ ht))
  rw [Bool.eq_iff_iff]; simpa only [query,ht,he,hr,ht',true_and,false_and,or_false] using hh.to_iff

private theorem singleton_bits {z x : V}
    (hu : ∀ y, P y = P z → y = z) (hx : x ≠ z) :
    anticompleteTo row P x (P z) = true ↔ ¬ (completeTo row P x (P z) = true) := by
  simp only [completeTo,anticompleteTo,decide_eq_true_eq]
  constructor
  · intro hn hp
    exact hn z rfl hx.symm (hp z rfl hx.symm)
  · intro hn w hw _ hadj
    apply hn
    intro u hu' _
    exact (hu w hw).trans (hu u hu').symm ▸ hadj

private theorem anti_eq (h : Proxies P L R T)
    (hx : x ∉ L ∪ R ∪ T) (hy : y ∉ L ∪ R ∪ T)
    (ha : Agree (query row P L R T) (L ∪ R ∪ T) x y) (z : V) :
    anticompleteTo row P x (P z) = anticompleteTo row P y (P z) := by
  by_cases h' : ∃ t ∈ R, P t = P z
  · obtain ⟨t,ht,he⟩ := h'
    have hl := h.lr t ht
    have ht' : t ∉ T := fun hh => h.rt t hh ht
    have hh := ha t (mem_union_left _ (mem_union_right _ ht))
    rw [Bool.eq_iff_iff]; simpa only [query,ht,he,hl,ht',true_and,false_and,or_false,false_or] using hh.to_iff
  · have one (u : V) (hu : P u = P z) : u ∈ L := by
      by_contra hn
      obtain ⟨t,ht,he⟩ := h.second u hn
      exact h' ⟨t,ht,he.trans hu⟩
    have hu (u : V) (he : P u = P z) : u = z := h.leftInj (one u he) (one z rfl) he
    have hz : z ∈ L ∪ R ∪ T := mem_union_left _ (mem_union_left _ (one z rfl))
    have hx' : x ≠ z := fun e => hx (e.symm ▸ hz)
    have hy' : y ≠ z := fun e => hy (e.symm ▸ hz)
    rw [Bool.eq_iff_iff,singleton_bits hu hx',singleton_bits hu hy',h.full_eq ha z]

private theorem label_eq (h : Proxies P L R T) (hx : x ∉ L ∪ R ∪ T)
    (ha : Agree (query row P L R T) (L ∪ R ∪ T) x y) : P x = P y := by
  obtain ⟨t,ht,he⟩ := h.third x (fun hr => hx (mem_union_left _ (mem_union_left _ hr)))
    (fun hr => hx (mem_union_left _ (mem_union_right _ hr)))
  have hh := ha t (mem_union_right _ ht)
  simpa only [query,ht,he,h.lt t ht,h.rt t ht,true_and,false_and,false_or,
    eq_self,eq_iff_iff,true_iff,eq_comm] using hh

/-- The responses determine both the old label and every attachment
bit, including labels not realized by any vertex. -/
theorem distinguish (h : Proxies P L R T)
    (hx : x ∉ L ∪ R ∪ T) (hy : y ∉ L ∪ R ∪ T)
    (ha : Agree (query row P L R T) (L ∪ R ∪ T) x y) :
    (P x, fun b => (completeTo row P x b, anticompleteTo row P x b)) =
    (P y, fun b => (completeTo row P y b, anticompleteTo row P y b)) := by
  refine Prod.ext (h.label_eq hx ha) ?_
  funext b
  by_cases hb : ∃ z, P z = b
  · obtain ⟨z,rfl⟩ := hb
    exact Prod.ext (h.full_eq ha z) (h.anti_eq hx hy ha z)
  · have h' (z : V) : P z ≠ b := fun he => hb ⟨z,he⟩
    simp [completeTo,anticompleteTo,h']

end Proxies

end KiwiLean.R399
