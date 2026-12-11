import KiwiLean.Wave5_6Continuation.ShiftKernel
import Mathlib.Order.Hom.Set
import Mathlib.Data.Finset.Sort

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

def chamber {n : ℕ} (p : Equiv.Perm (Fin n)) : Set (Tape n) :=
  {x | ∀ i j, x i < x j ↔ p i < p j}

theorem measurable_chamber {n : ℕ} (p : Equiv.Perm (Fin n)) : MeasurableSet (chamber p) := by
  rw [show chamber p = ⋂ i : Fin n, ⋂ j : Fin n, {x : Tape n | x i < x j ↔ p i < p j} by
    ext x; simp [chamber]]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have H := measurableSet_lt (measurable_pi_apply (X:=fun _ : Fin n => I) i)
    (measurable_pi_apply j)
  by_cases h : p i < p j
  · simpa only [h,iff_true] using H
  · simp only [h,iff_false]
    exact H.compl

theorem chamber_exists {n : ℕ} {x : Tape n} (hx : Function.Injective x) :
    ∃ p : Equiv.Perm (Fin n), x ∈ chamber p := by
  classical
  let S := Finset.univ.image x
  have hC : S.card = n := by simp [S,Finset.card_image_of_injective _ hx]
  let e := S.orderIsoOfFin hC
  let f (i : Fin n) : S := ⟨x i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let g (i : Fin n) := e.symm (f i)
  have hg : Function.Injective g := fun a b h => hx (congrArg Subtype.val (e.symm.injective h))
  let p := Equiv.ofBijective g ⟨hg,Finite.surjective_of_injective hg⟩
  refine ⟨p,?_⟩
  intro i j
  change f i < f j ↔ e.symm (f i) < e.symm (f j)
  exact e.symm.lt_iff_lt.symm

theorem chamber_injective {n : ℕ} {p : Equiv.Perm (Fin n)} {x : Tape n}
    (h : x ∈ chamber p) : Function.Injective x := by
  intro i j he
  rcases lt_trichotomy (p i) (p j) with hh | hh | hh
  · exact (ne_of_lt ((h i j).mpr hh) he).elim
  · exact p.injective hh
  · exact (ne_of_lt ((h j i).mpr hh) he.symm).elim

theorem chamber_unique {n : ℕ} {p q : Equiv.Perm (Fin n)} {x : Tape n}
    (hp : x ∈ chamber p) (hq : x ∈ chamber q) : p = q := by
  let e : Fin n ≃o Fin n :=
    { toEquiv := p.symm.trans q
      map_rel_iff' := by
        intro a b
        change q (p.symm a) ≤ q (p.symm b) ↔ a ≤ b
        rw [← not_lt,← not_lt,← (hq _ _),hp]
        simp }
  have H : e = OrderIso.refl (Fin n) := Subsingleton.elim _ _
  apply Equiv.ext
  intro i
  have he := congrArg (fun E : Fin n ≃o Fin n => E (p i)) H
  change q (p.symm (p i)) = p i at he
  simpa using he.symm

theorem tape_no_ties {n : ℕ} : ∀ᵐ x : Tape n ∂volume, Function.Injective x := by
  cases n with
  | zero => exact Filter.Eventually.of_forall (fun _ _ _ _ => Subsingleton.elim _ _)
  | succ n =>
    have H (i j : Fin (n+1)) (h : j ≠ i) :
        (volume : Measure (Tape (n+1))) {x | x i = x j} = 0 := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => I) i
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq h
      let S : Set (I × Tape n) := {p | p.1 = p.2 k}
      have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst
        ((measurable_pi_apply k).comp measurable_snd)
      have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => I) i).measure_preimage
        hS.nullMeasurableSet
      have hpre : e ⁻¹' S = {x | x i = x j} := by
        ext x
        change (x i = x (i.succAbove k)) ↔ x i = x j
        rw [hk]
      rw [← hpre,he]
      change ((volume : Measure I).prod (volume : Measure (Tape n))) S = _
      rw [Measure.prod_apply_symm hS]
      have he (y : Tape n) : ((fun t : I => (t,y)) ⁻¹' S) = {y k} := rfl
      simp_rw [he,measure_singleton,lintegral_zero]
    have hn (i j : Fin (n+1)) : ∀ᵐ x : Tape (n+1) ∂volume, x i = x j → i = j := by
      by_cases h : j = i
      · exact Filter.Eventually.of_forall (fun _ _ => h.symm)
      · have he := H i j h
        rw [ae_iff,show {a : Tape (n+1) | ¬ (a i = a j → i = j)} = {a | a i = a j} by
          ext x; simp [Ne.symm h]]
        exact he
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hn i))] with x hx
    exact hx

theorem chamber_equal_mass {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (volume : Measure (Tape n)) (chamber p) = (volume : Measure (Tape n)) (chamber 1) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => I) p.symm
  have he := (volume_measurePreserving_piCongrLeft (fun _ : Fin n => I) p.symm).measure_preimage
    (measurable_chamber p).nullMeasurableSet
  have heq : e ⁻¹' (chamber p) = chamber 1 := by
    ext x
    have hc (i : Fin n) : e x i = x (p i) := by
      have H := MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => I) p.symm x (p i)
      simpa only [e,Equiv.symm_apply_apply] using H
    change (∀ i j, e x i < e x j ↔ p i < p j) ↔ (∀ i j, x i < x j ↔ i < j)
    simp only [hc]
    exact ⟨fun h i j => by simpa using h (p.symm i) (p.symm j), fun h i j => h _ _⟩
  rw [← he,heq]

theorem chamber_real_mass {n : ℕ} (p : Equiv.Perm (Fin n)) :
    (volume : Measure (Tape n)).real (chamber p) = ((n.factorial:ℕ):ℝ)⁻¹ := by
  have hem : (⋃ p : Equiv.Perm (Fin n), chamber p) = {x | Function.Injective x} := by
    ext x
    exact ⟨fun h => let ⟨_,hp⟩ := Set.mem_iUnion.mp h; chamber_injective hp,
      fun h => Set.mem_iUnion.mpr (chamber_exists h)⟩
  have huniv : (volume : Measure (Tape n)).real (⋃ p : Equiv.Perm (Fin n), chamber p) = 1 := by
    rw [hem,measureReal_def]
    have he : {x : Tape n | Function.Injective x} =ᵐ[(volume : Measure (Tape n))] Set.univ := by
      filter_upwards [tape_no_ties (n:=n)] with x hx using by simp [hx]
    simp [measure_congr he]
  rw [measureReal_iUnion_fintype (fun _ _ h => Set.disjoint_left.mpr
    (fun _ ha hb => h (chamber_unique ha hb))) measurable_chamber] at huniv
  simp only [measureReal_def,chamber_equal_mass,Finset.sum_const,Finset.card_univ,
    Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at huniv
  have hN : (((n.factorial:ℕ):ℝ)) ≠ 0 := by positivity
  rw [measureReal_def]
  rw [chamber_equal_mass]
  field_simp [hN]
  linarith

#print axioms chamber_real_mass
end
end KiwiLean.Wave5_6.Continuation
