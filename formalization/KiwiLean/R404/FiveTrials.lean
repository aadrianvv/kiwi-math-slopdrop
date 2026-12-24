import KiwiLean.R404.FiveFan

/-! A common two-stage Harris estimate for outward and inward gluing.
Same-colour tubes may overlap. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Filter Function KiwiLean.R398.Arm Pivotal ArmMenger Nolin.Gates Clock
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
open scoped Classical

structure Trials (h N : ℕ) where
  nodes : Fin 5 → Finset Site
  length : ∀ i, (nodes i).card ≤ N
  apart : ∀ i j, kind i ≠ kind j → Disjoint (tube (nodes i) h) (tube (nodes j) h)

namespace Trials
variable {h N : ℕ} (P : Trials h N)

def pool (s : Bool) : Finset Site :=
  (Finset.univ.filter fun i => kind i = !s).biUnion P.nodes

theorem pool_card (s : Bool) : (P.pool s).card ≤ 5*N := by
  let I := Finset.univ.filter fun i => kind i = !s
  have bound : I.card ≤ 5 := (Finset.card_le_univ I).trans (by simp)
  have size := Finset.card_biUnion_le (s:=I) (t:=P.nodes)
  apply (size.trans (Finset.sum_le_sum (fun i _ => P.length i))).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ bound

theorem mem_pool {s : Bool} {z : Site} :
    z ∈ tube (P.pool s) h ↔ ∃ i, kind i = !s ∧ z ∈ tube (P.nodes i) h := by
  simp only [tube,pool,mem_iUnion,Finset.mem_biUnion,Finset.mem_filter,Finset.mem_univ,true_and]
  grind

theorem disjoint : Disjoint (tube (P.pool false) h) (tube (P.pool true) h) := by
  refine disjoint_left.mpr ?_
  intro z a b
  obtain ⟨i,hi,zi⟩ := P.mem_pool.mp a
  obtain ⟨j,hj,zj⟩ := P.mem_pool.mp b
  exact disjoint_left.mp (P.apart i j (by rw [hi,hj]; decide)) zi zj

theorem good {ω : Config} (white : ω ∈ linked (P.pool false) h)
    (dark : flipColors ω ∈ linked (P.pool true) h) :
    ∀ i, paint (!(kind i)) ω ∈ linked (P.nodes i) h := by
  intro i
  have H (s : Bool) : paint s ω ∈ linked (P.pool s) h := by
    cases s
    · exact white
    exact dark
  refine mem_iInter₂.mpr ?_
  intro z hz
  exact mem_iInter₂.mp (H _) z (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Bool.not_not _).symm⟩,hz⟩)

def maintains (A : Set Config) : Prop :=
  ∀ ⦃ω ν : Config⦄ ⦃s : Bool⦄, ω ∈ A → (∀ x, ω x = !s → ν x = !s) →
    EqOn ω ν (tube (P.pool s) h)ᶜ → ν ∈ A

theorem pay (N : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ {h : ℕ} (P : Trials h N) {S : Set Site} {A B : Set Config},
    3 ≤ h → S.Finite → ReadsColors S A → P.maintains A →
    (∀ ⦃ω : Config⦄, ω ∈ A → (∀ i, paint (!(kind i)) ω ∈ linked (P.nodes i) h) → ω ∈ B) →
    (siteLaw critical).real A * c ≤ (siteLaw critical).real B := by
  obtain ⟨q,qp,q1,law⟩ := linked_critical
  let d := q^(5*N)
  have dp : 0 < d := by unfold d; positivity
  refine ⟨d*d,mul_pos dp dp,?_⟩
  intro h P S A B hp fin rd maintain attach
  have paid (s : Bool) : d ≤ (siteLaw critical).real (linked (P.pool s) h) :=
    (pow_le_pow_of_le_one qp.le q1 (P.pool_card s)).trans (law h hp _)
  have inc : IncreasingOnSites (tube (P.pool false) h) A :=
    fun {_ _} hit up same => maintain (s:=false) hit up same
  have up := siteLaw_partial_harris critical fin (finite_tube ..) rd (linked_reads ..)
    inc (linked_inc ..)
  let E := A ∩ linked (P.pool false) h
  have fall : IncreasingOnSites (tube (P.pool true) h) (flipColors ⁻¹' E) := by
    intro ω ν hω up same
    obtain ⟨yes,white⟩ := hω
    refine ⟨maintain (s:=true) yes ?_ (fun {_} hz => congrArg Bool.not (same hz)),
      (linked_reads _ _ ?_).mp white⟩
    · intro x hx
      change (!ω x) = false at hx
      change (!ν x) = false
      simp only [Bool.not_eq_false'] at hx ⊢
      exact up x hx
    intro x hx
    exact congrArg Bool.not (same (disjoint_left.mp P.disjoint hx))
  have read : ReadsColors (S ∪ tube (P.pool false) h) E :=
    fun {_ _} eq => and_congr (rd (eq.mono subset_union_left))
      (linked_reads _ _ (eq.mono subset_union_right))
  have dualRead : ReadsColors (S ∪ tube (P.pool false) h) (flipColors ⁻¹' E) :=
    fun {_ _} eq => read (fun {_} hz => congrArg Bool.not (eq hz))
  have small := fin.union (finite_tube (P.pool false) h)
  have down := siteLaw_partial_harris critical small (finite_tube ..) dualRead
    (linked_reads ..) fall (linked_inc ..)
  have mp : MeasurePreserving flipColors (siteLaw critical) (siteLaw critical) :=
    ⟨measurable_flipColors,criticalLaw_map_flip⟩
  rw [mp.measureReal_preimage (read.measurableSet small).nullMeasurableSet] at down
  rw [← mul_assoc]
  apply (mul_le_mul ((mul_le_mul_of_nonneg_left (paid false) measureReal_nonneg).trans up)
    (paid true) dp.le measureReal_nonneg).trans
  apply down.trans
  apply le_trans _ (Shore.flip_le B)
  refine measureReal_mono ?_
  rintro ω ⟨⟨yes,white⟩,dark⟩
  exact attach yes (P.good white (by rw [Shore.flip_involutive ω]; exact dark))

#print axioms pay
end Trials
end KiwiLean.R404.Triangular.Five
