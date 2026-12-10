module

public import KiwiLean.Audit2_3ColorShape
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Ring

/-! Enumerating color-one sextics of types 6, 42, and 33. -/

@[expose] public section
namespace KiwiLean.Audit2_3

open Finset

variable (n : ℕ) [NeZero n]

private theorem card_skip_scalar (k a : ℕ) (hk : k.Coprime n)
    (t : ZMod n) (ht : (k : ZMod n)*t=1) :
    Nat.card {i : ZMod n // (a : ZMod n)*i ≠ t} = n - residueUnitFlag (k*a) n := by
  classical
  have hu := (ZMod.isUnit_iff_coprime k n).mpr hk
  let p (i : ZMod n) : Prop := (a : ZMod n)*i = t
  have he : {i : ZMod n // p i} ≃ {i : ZMod n // ((k*a : ℕ) : ZMod n)*i=1} :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun i => by
      change ((a : ZMod n)*i=t) ↔ ((k*a : ℕ) : ZMod n)*i=1
      rw [Nat.cast_mul, mul_assoc, ← ht]
      exact ⟨congrArg ((k : ZMod n)*·),fun h => hu.mul_right_injective h⟩)
  have hcard : Nat.card {i : ZMod n // p i} = residueUnitFlag (k*a) n :=
    (Nat.card_congr he).trans (card_mul_eq_one n (k*a))
  calc
    Nat.card {i : ZMod n // ¬p i} = n - Nat.card {i : ZMod n // p i} := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype_compl, ZMod.card]
    _ = _ := by rw [hcard]

private abbrev OrderedEquation (k a : ℕ) :=
  {p : ZMod n × ZMod n // p.1 ≠ p.2 ∧ (k : ZMod n)*((a : ZMod n)*p.1+p.2)=1}

private theorem card_orderedEquation (k a : ℕ) :
    Nat.card (OrderedEquation n k a) =
      residueUnitFlag k n * (n - residueUnitFlag (k*(a+1)) n) := by
  by_cases hk : k.Coprime n
  · obtain ⟨t,ht,_⟩ := existsUnique_mul_eq_one n k hk
    have hu := (ZMod.isUnit_iff_coprime k n).mpr hk
    have diag (i : ZMod n) :
        i = t - (a : ZMod n)*i ↔ ((a+1 : ℕ) : ZMod n)*i=t := by
      rw [eq_sub_iff_add_eq]
      rw [show i + (a : ZMod n)*i = ((a+1 : ℕ) : ZMod n)*i by
        push_cast
        ring]
    let e : {i : ZMod n // ((a+1 : ℕ) : ZMod n)*i ≠ t} ≃ OrderedEquation n k a :=
      Equiv.ofBijective (fun i => ⟨(i.val,t-(a : ZMod n)*i.val),
        fun h => i.property ((diag i.val).mp h), by
          change (k : ZMod n)*((a : ZMod n)*i.val+(t-(a : ZMod n)*i.val))=1
          rw [add_comm ((a : ZMod n)*i.val), sub_add_cancel, ht]⟩) (by
        constructor
        · intro u v he
          exact Subtype.ext (congrArg (fun p : OrderedEquation n k a => p.val.1) he)
        · intro p
          have hp : (a : ZMod n)*p.val.1+p.val.2=t :=
            hu.mul_right_injective (p.property.2.trans ht.symm)
          have hp' : p.val.2 = t - (a : ZMod n)*p.val.1 :=
            eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hp)
          exact ⟨⟨p.val.1, fun h => p.property.1 (((diag _).mpr h).trans hp'.symm)⟩,
            Subtype.ext (Prod.ext rfl hp'.symm)⟩)
    rw [Nat.card_congr e.symm, card_skip_scalar n k (a+1) hk t ht,
      show residueUnitFlag k n = 1 from ite_eq_left hk, Nat.one_mul]
  · let _ : IsEmpty (OrderedEquation n k a) :=
      ⟨fun p => hk (coprime_of_mul_eq_one n p.property.2)⟩
    rw [Nat.card_of_isEmpty, show residueUnitFlag k n = 0 from ite_eq_right hk, Nat.zero_mul]

omit [NeZero n] in
private theorem card_uniform_six_one :
    Nat.card (UniformSupports n 6 1) = residueUnitFlag 6 n := by
  let e : {x : ZMod n // (6 : ZMod n)*x=1} ≃ UniformSupports n 6 1 :=
    Equiv.ofBijective (fun i : {x : ZMod n // (6 : ZMod n)*x=1} =>
      (⟨{i.val}, card_singleton _, by
        change (6 : ZMod n) * (∑ x ∈ ({i.val} : Finset (ZMod n)), x) = 1
        rw [sum_singleton]
        exact i.property⟩ : UniformSupports n 6 1)) (by
    constructor
    · intro i j he
      have h : ({i.val} : Finset (ZMod n)) = {j.val} := congrArg Subtype.val he
      exact Subtype.ext (singleton_inj.mp h)
    · intro s
      obtain ⟨i,hi⟩ := card_eq_one.mp s.property.1
      have hh := s.property.2
      rw [hi, sum_singleton] at hh
      exact ⟨⟨i,hh⟩,Subtype.ext hi.symm⟩)
  rw [Nat.card_congr e.symm]
  exact card_mul_eq_one n 6

theorem typeCount_color_six :
    typeCount (colorClass n) ({6} : Multiset ℕ) = residueUnitFlag 6 n :=
  (typeCount_color_six_card n).trans (card_uniform_six_one n)

private theorem card_ordered42 :
    Nat.card (Ordered42 n) = residueUnitFlag 2 n * (n - residueUnitFlag 3 n) := by
  let e : Ordered42 n ≃ OrderedEquation n 2 2 :=
    Equiv.subtypeEquiv (Equiv.refl _) (fun p => by
      change (p.1 ≠ p.2 ∧ 4*p.1+2*p.2=1) ↔ (p.1 ≠ p.2 ∧ 2*(2*p.1+p.2)=1)
      rw [show (2 : ZMod n)*(2*p.1+p.2)=4*p.1+2*p.2 by ring])
  rw [Nat.card_congr e, card_orderedEquation]
  change residueUnitFlag 2 n * (n - residueUnitFlag 6 n) = _
  rw [residueUnitFlag_six]
  by_cases h : Nat.Coprime 2 n
  · simp only [residueUnitFlag, ite_eq_left h, Nat.one_mul]
  · simp only [residueUnitFlag, ite_eq_right h, Nat.zero_mul]

theorem typeCount_color_42 :
    typeCount (colorClass n) ({4,2} : Multiset ℕ) =
      residueUnitFlag 2 n * (n - residueUnitFlag 3 n) :=
  (typeCount_color_42_card n).trans (card_ordered42 n)

#print axioms typeCount_color_six
#print axioms typeCount_color_42


private abbrev Marked33 :=
  Σ s : UniformSupports n 3 2, ↥s.val

omit [NeZero n] in
private def markOrdered33 (p : OrderedEquation n 3 1) : Marked33 n := by
  let i := p.val.1
  let j := p.val.2
  have hne : i ≠ j := p.property.1
  refine ⟨⟨{i,j}, by simp [hne], ?_⟩, ⟨i, by simp⟩⟩
  rw [sum_pair hne]
  simpa only [Nat.cast_one, one_mul] using p.property.2

omit [NeZero n] in
private noncomputable def oriented33_equiv : OrderedEquation n 3 1 ≃ Marked33 n :=
  Equiv.ofBijective (markOrdered33 n) (by
    constructor
    · intro p q he
      have hi : p.val.1 = q.val.1 := congrArg (fun u : Marked33 n => u.snd.val) he
      have hs : ({p.val.1,p.val.2} : Finset (ZMod n)) = {q.val.1,q.val.2} :=
        congrArg (fun u : Marked33 n => u.fst.val) he
      have hj : p.val.2 ∈ ({q.val.1,q.val.2} : Finset (ZMod n)) := by
        rw [← hs]
        simp
      apply Subtype.ext
      apply Prod.ext hi
      rcases (mem_insert.mp hj) with h | h
      · exact (p.property.1 (hi.trans h.symm)).elim
      · exact mem_singleton.mp h
    · rintro ⟨s,i⟩
      obtain ⟨u,v,hn,hs⟩ := card_eq_two.mp s.property.1
      have key (a b : ZMod n) (hne : a ≠ b) (hs' : ({a,b} : Finset (ZMod n)) = s.val)
          (hi : a=i.val) : ∃ p, markOrdered33 n p = ⟨s,i⟩ := by
        have hc := s.property.2
        rw [← hs', sum_pair hne] at hc
        let p : OrderedEquation n 3 1 := ⟨(a,b), hne, by simpa only [Nat.cast_one, one_mul] using hc⟩
        refine ⟨p, Sigma.ext (Subtype.ext hs') ?_⟩
        exact (Subtype.heq_iff_coe_eq (fun t => Iff.of_eq
          (congrArg (fun P : Finset (ZMod n) => t ∈ P) hs'))).mpr hi
      have hi : i.val ∈ ({u,v} : Finset (ZMod n)) := hs ▸ i.property
      rcases mem_insert.mp hi with h | h
      · exact key u v hn hs.symm h.symm
      · exact key v u (Ne.symm hn) ((pair_comm v u).trans hs.symm) (mem_singleton.mp h).symm)

private theorem card_oriented33 :
    Nat.card (OrderedEquation n 3 1) = 2*Nat.card (UniformSupports n 3 2) := by
  classical
  let _ : Fintype (UniformSupports n 3 2) := by unfold UniformSupports; infer_instance
  rw [Nat.card_congr (oriented33_equiv n), Nat.card_sigma]
  have hc (s : UniformSupports n 3 2) : Nat.card ↥s.val = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, s.property.1]
  calc
    _ = ∑ _ : UniformSupports n 3 2, 2 := sum_congr rfl (fun s _ => hc s)
    _ = _ := by simp [Nat.card_eq_fintype_card, Nat.mul_comm]

theorem double_typeCount_color_33 :
    2*typeCount (colorClass n) ({3,3} : Multiset ℕ) =
      residueUnitFlag 3 n * (n - residueUnitFlag 2 n) := by
  rw [typeCount_color_33_card, ← card_oriented33, card_orderedEquation]
  change residueUnitFlag 3 n * (n - residueUnitFlag 6 n) = _
  rw [residueUnitFlag_six]
  by_cases h : Nat.Coprime 3 n
  · simp only [residueUnitFlag, ite_eq_left h, Nat.one_mul, Nat.mul_one]
  · simp only [residueUnitFlag, ite_eq_right h, Nat.zero_mul]

#print axioms double_typeCount_color_33

end KiwiLean.Audit2_3
