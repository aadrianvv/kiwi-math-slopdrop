import KiwiLean.P25a.CarrierFamilies
import Mathlib.Order.CountableDenseLinearOrder

/-! R407 §§4 and 8. Choose a left rational interval containing the first
block of selected points. Choose the frame inside it, leaving the entire
block in the smaller patch and keeping the second block exterior. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α : Type*} {G : GroupOn α} {I : ℚ ↪ α} {m h : ℕ}

def Framing (G : GroupOn α) (h : ℕ) :=
  ∀ (I : ℚ ↪ α), Carrier G I → ∀ (d : ℚ ↪o ℚ) (p q : Fin h ↪o ℚ),
    (∀ i t, p i < d t) → (∀ i t, d t < q i) →
    ∀ g ∈ G, (∀ i, g (I (p i)) = I (p i)) → (∀ i, g (I (q i)) = I (q i)) →
      ∀ y ∈ PersistentPatch G (I ∘ d), g y ∈ PersistentPatch G I

private theorem middle (h : ℕ) (u : Fin (m+1) → ℚ) :
    ∃ (d : ℚ ↪o ℚ) (p q : Fin h ↪o ℚ), (∀ i t, p i < d t) ∧ (∀ i t, d t < q i) ∧
      ∀ j, ∃ t, d t = u j := by
  obtain ⟨c,hc⟩ := Finite.exists_ge u
  obtain ⟨d,hd⟩ := Finite.exists_le u
  obtain ⟨a,ac⟩ := exists_lt c
  obtain ⟨b,db⟩ := exists_gt d
  have ha (i) := lt_of_lt_of_le ac (hc i)
  have hb (i) := lt_of_le_of_lt (hd i) db
  let : Nonempty (Set.Ioo a b) := ⟨⟨u 0,ha _,hb _⟩⟩
  let e := (Order.iso_of_countable_dense ℚ (Set.Ioo a b)).some
  let d : ℚ ↪o ℚ := e.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  obtain ⟨P,hP,cP⟩ := (Set.Iio_infinite a).exists_subset_card_eq h
  obtain ⟨Q,hQ,cQ⟩ := (Set.Ioi_infinite b).exists_subset_card_eq h
  refine ⟨d,P.orderEmbOfFin cP,Q.orderEmbOfFin cQ,?_,?_,?_⟩
  · exact fun i t => lt_trans (hP (P.orderEmbOfFin_mem cP i)) (e t).property.1
  · exact fun i t => lt_trans (e t).property.2 (hQ (Q.orderEmbOfFin_mem cQ i))
  · exact fun i => ⟨e.symm ⟨u i,ha _,hb _⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

private theorem exterior_right (seq : Carrier G I) {a z : ℚ} (az : a ≤ z)
    (r : ℚ ↪o ℚ) (small : ∀ t, r t < a) : I z ∉ PersistentPatch G (I ∘ r) := by
  classical
  have off : ∀ x ∈ ({I z} : Finset α), ∃ t ∉ Set.Iio a, I t = x :=
    fun _ hx => ⟨z,not_lt.mpr az,(mem_singleton.mp hx).symm⟩
  have h := convex_gap_indiscernible seq.1 Set.ordConnected_Iio off
  rw [empty_union] at h
  exact fun bad => bad ∅ (fun n p q _ _ => h n (p.trans r) (q.trans r)
    (fun i => small (p i)) (fun i => small (q i)))

theorem many_side {X : Set α} {W : Finset α} (e : Fin (m+1) ↪o ℚ)
    (inW : ∀ i, I (e i) ∈ W) (inX : ∀ i, I (e i) ∈ X) :
    m < (side W X).card := by
  let f := e.toEmbedding.trans I
  have sub : univ.map f ⊆ side W X := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_side.mpr ⟨inW i,inX i⟩
  change m+1 ≤ _
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card sub

theorem Carrier.cut [Countable α] [DecidableEq α] (seq : Carrier G I)
    (cl : Closed G) (o : Oligo G Set.univ) (laws : SequenceLaws G)
    (bound : UniformPatches G) (frame : Framing G h) (hm : h+h+1 ≤ m)
    {W : Finset α} (e : Fin ((m+1)+(m+1)) ↪o ℚ) (inW : ∀ i, I (e i) ∈ W) :
    CanCut G m W := by
  classical
  let l := (Fin.castAddOrderEmb (m+1) (n := m+1)).trans e
  let v : Fin (m+1) ↪o ℚ := (Fin.natAddOrderEmb (m+1) (m := m+1)).trans e
  let a := v 0
  have small (i : Fin (m+1)) : l i < a := by
    apply e.strictMono
    change i.val < m+1+0
    omega
  let f := (Order.iso_of_countable_dense ℚ (Set.Iio a)).some
  let r := f.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  let u (i : Fin (m+1)) := f.symm ⟨l i,small i⟩
  have eq (i : Fin (m+1)) : r (u i) = l i := congrArg Subtype.val (f.apply_symm_apply _)
  obtain ⟨d,p,q,lo,hi,hit⟩ := middle h u
  let J := r.toEmbedding.trans I
  let L := d.toEmbedding.trans J
  have j := seq.subrow r
  have k := j.subrow d
  let P := univ.image (J ∘ p)
  let Q := univ.image (J ∘ q)
  let S := insert (L 0) (P ∪ Q)
  let X := sweep G S (PersistentPatch G L)
  have size : S.card ≤ m := by
    have cp : P.card ≤ h := card_image_le.trans (by simp)
    have cq : Q.card ≤ h := card_image_le.trans (by simp)
    exact (card_insert_le ..).trans ((Nat.add_le_add_right
      ((card_union_le ..).trans (Nat.add_le_add cp cq)) 1).trans hm)
  have fin : ExteriorFinite G X := laws.swept bound k (k.own 0) (mem_insert_self ..)
  apply balanced_cut cl o stable_sweep fin size
  · apply many_side (I := I) l (fun i => inW _)
    intro i
    obtain ⟨t,ht⟩ := hit i
    rw [← eq,← ht]
    exact subset_sweep (k.own t)
  · apply many_side (I := I) v (fun i => inW _)
    rintro i ⟨g,hg,y,hy,gy⟩
    have left (i : Fin h) : g (J (p i)) = J (p i) :=
      hg.2 _ (mem_insert_of_mem (mem_union_left _
        (mem_image_of_mem (J ∘ p) (mem_univ i))))
    have right (i : Fin h) : g (J (q i)) = J (q i) :=
      hg.2 _ (mem_insert_of_mem (mem_union_right _
        (mem_image_of_mem (J ∘ q) (mem_univ i))))
    have m := frame J j d p q lo hi g hg.1 left right y hy
    rw [gy] at m
    exact exterior_right seq (v.monotone (Fin.zero_le i)) r (fun t => (f t).property) m

#print axioms Carrier.cut
end KiwiLean.P25a
