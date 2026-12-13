import KiwiLean.P6c.JoinBase

/-! Isolated leaves make the exceptional subset of slots uniform. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

private theorem slot_perm {I : Type} [Fintype I] [LinearOrder I]
    (s t : Finset I) (h : s.card = t.card) :
    ∃ p : Equiv.Perm I, s.map p.toEmbedding = t ∧
      ∀ a ∈ s, ∀ b ∈ s, a < b → p a < p b := by
  let e : ↥s ≃o ↥t :=
    (Fintype.orderIsoFinOfCardEq ↥s rfl).symm.trans
      (Fintype.orderIsoFinOfCardEq ↥t (by simpa using h.symm))
  let f : {a : I // a ∉ s} ≃ {a : I // a ∉ t} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl (fun a ↦ a ∈ s),
        Fintype.card_subtype_compl (fun a ↦ a ∈ t)]
      simp [h])
  let p : Equiv.Perm I := (Equiv.sumCompl (fun a ↦ a ∈ s)).symm.trans
    ((Equiv.sumCongr e.toEquiv f).trans (Equiv.sumCompl (fun a ↦ a ∈ t)))
  have hp (a : I) (ha : a ∈ s) : p a = (e ⟨a,ha⟩).val := by
    dsimp only [p, Equiv.trans_apply]
    rw [Equiv.sumCompl_symm_apply_of_pos ha]
    rfl
  refine ⟨p, ?_, ?_⟩
  · apply Finset.eq_of_subset_of_card_le _ (by rw [card_map, h])
    intro a ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    change p b ∈ t
    rw [hp b hb]
    exact (e ⟨b,hb⟩).property
  · intro a ha b hb hab
    rw [hp a ha, hp b hb]
    exact e.strictMono (show (⟨a,ha⟩ : ↥s) < ⟨b,hb⟩ from hab)

variable {L : Type} [Fintype L] [PartialOrder L] [DecidableEq L]

/-- Every comparison of the leaf order stays inside X. -/
def Isolated (X : Finset L) : Prop := ∀ a b : L, a < b → a ∈ X ∧ b ∈ X

def slots (X : Finset L) (w : Rk L) : Finset (Fin (Fintype.card L)) :=
  X.map w.val.toEmbedding

omit [DecidableEq L] in
theorem slots_card (X : Finset L) (w : Rk L) : (slots X w).card = X.card := by rw [slots, Finset.card_map]

omit [DecidableEq L] in
private theorem retime_exists (X : Finset L) (iso : Isolated X)
    (g : Equiv.Perm (Fin (Fintype.card L))) :
    ∃ r : Rk L → Rk L, Function.Injective r ∧
      ∀ w, slots X (r w) = (slots X w).map g.toEmbedding := by
  let I := Fin (Fintype.card L)
  have pick (s : Finset I) := slot_perm s (s.map g.toEmbedding) (by simp)
  let p (s : Finset I) := (pick s).choose
  let r (w : Rk L) : Rk L := ⟨w.val.trans (p (slots X w)), by
    intro a b hab
    obtain ⟨ha,hb⟩ := iso a b hab
    exact (pick (slots X w)).choose_spec.2 (w.val a) (mem_map.mpr ⟨a,ha,rfl⟩)
      (w.val b) (mem_map.mpr ⟨b,hb,rfl⟩) (w.property hab)⟩
  have hr (w : Rk L) : slots X (r w) = (slots X w).map g.toEmbedding := by
    rw [← (pick (slots X w)).choose_spec.1]
    change X.map (w.val.trans (p (slots X w))).toEmbedding =
      (X.map w.val.toEmbedding).map (p (slots X w)).toEmbedding
    rw [Finset.map_map]
    rfl
  refine ⟨r,?_,hr⟩
  intro u v huv
  have he : slots X u = slots X v := Finset.map_injective g.toEmbedding
    ((hr u).symm.trans ((congrArg (slots X) huv).trans (hr v)))
  apply Subtype.ext
  apply Equiv.ext
  intro a
  have hp : p (slots X u) (u.val a) = p (slots X v) (v.val a) :=
    congrArg (fun w : Rk L ↦ w.val a) huv
  rw [he] at hp
  exact (p _).injective hp

omit [DecidableEq L] in
private theorem transport_le (X : Finset L) (iso : Isolated X)
    (g : Equiv.Perm (Fin (Fintype.card L)))
    (Q R : Finset (Fin (Fintype.card L)) → Prop)
    [Fintype {w : Rk L // Q (slots X w)}] [Fintype {w : Rk L // R (slots X w)}]
    (h : ∀ s, Q s → R (s.map g.toEmbedding)) :
    Fintype.card {w : Rk L // Q (slots X w)} ≤
      Fintype.card {w : Rk L // R (slots X w)} := by
  obtain ⟨r,hi,hr⟩ := retime_exists X iso g
  let f (w : {w : Rk L // Q (slots X w)}) : {w : Rk L // R (slots X w)} :=
    ⟨r w.val, by rw [hr]; exact h _ w.property⟩
  exact Fintype.card_le_of_injective f (fun _ _ he ↦ Subtype.ext (hi (congrArg Subtype.val he)))

theorem slots_uniform (X : Finset L) (iso : Isolated X)
    (s t : Finset (Fin (Fintype.card L))) (h : s.card = t.card) :
    Fintype.card {w : Rk L // slots X w = s} =
      Fintype.card {w : Rk L // slots X w = t} := by
  obtain ⟨p,hp,_⟩ := slot_perm s t h
  obtain ⟨q,hq,_⟩ := slot_perm t s h.symm
  exact le_antisymm
    (transport_le X iso p (· = s) (· = t) (by rintro _ rfl; exact hp))
    (transport_le X iso q (· = t) (· = s) (by rintro _ rfl; exact hq))

theorem slot_marginal (X : Finset L) (iso : Isolated X) (i : Fin (Fintype.card L)) :
    Fintype.card L * Fintype.card {w : Rk L // i ∈ slots X w} =
      Fintype.card (Rk L) * X.card := by
  let n (j : Fin (Fintype.card L)) := Fintype.card {w : Rk L // j ∈ slots X w}
  have h (a b : Fin (Fintype.card L)) : n a ≤ n b := by
    apply transport_le X iso (Equiv.swap a b) (fun s ↦ a ∈ s) (fun s ↦ b ∈ s)
    intro s ha
    exact mem_map.mpr ⟨a,ha,by simp⟩
  calc
    _ = ∑ j : Fin (Fintype.card L), n j := by
      have he (j) : n j = n i := le_antisymm (h j i) (h i j)
      rw [Finset.sum_const_nat (m := n i) (fun j _ ↦ he j)]
      simp [n]
    _ = ∑ j : Fin (Fintype.card L), ∑ w : Rk L, if j ∈ slots X w then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      simp [n, Fintype.card_subtype]
    _ = ∑ _w : Rk L, X.card := by
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      simpa using (Finset.card_eq_sum_ite
        (Finset.subset_univ (slots X w))).symm.trans (slots_card X w)
    _ = _ := by simp

def Boundary (X : Finset L) (i j : Fin (Fintype.card L)) (w : Rk L) : Prop :=
  i ∈ slots X w ∨ j ∈ slots X w

theorem boundary_bound (X : Finset L) (iso : Isolated X) (i j : Fin (Fintype.card L)) :
    Fintype.card L * Fintype.card {w : Rk L // Boundary X i j w} ≤
      2 * X.card * Fintype.card (Rk L) := by
  have bound : Fintype.card {w : Rk L // Boundary X i j w} ≤
      Fintype.card {w : Rk L // i ∈ slots X w} +
      Fintype.card {w : Rk L // j ∈ slots X w} := by
    rw [Fintype.card_subtype (Boundary X i j),
      Fintype.card_subtype (fun w : Rk L ↦ i ∈ slots X w),
      Fintype.card_subtype (fun w : Rk L ↦ j ∈ slots X w)]
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro w hw
    have H := (mem_filter.mp hw).2
    exact mem_union.mpr (H.imp (fun hi ↦ mem_filter.mpr ⟨mem_univ _,hi⟩)
      (fun hj ↦ mem_filter.mpr ⟨mem_univ _,hj⟩))
  refine (Nat.mul_le_mul_left _ bound).trans ?_
  rw [Nat.mul_add, slot_marginal X iso i, slot_marginal X iso j]
  exact le_of_eq (by ring)

end
end KiwiLean.P6c.Join
