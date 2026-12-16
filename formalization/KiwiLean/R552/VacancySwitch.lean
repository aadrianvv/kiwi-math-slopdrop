import KiwiLean.R552.RectangularVacancies

/-!
# A conditional vacancy estimate by switching one matched edge

Fix vertices x and y on opposite sides. In each matching in which both
are free, replace a matched edge ab by xb, leaving a free. The marked
vacancy a and resulting matching determine the input: the unique edge
at x reveals b. The vertex y is still free.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Profile.Near

variable {A B : Type*} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    {G : SimpleGraph (A ⊕ B)} {r t : ℕ} (h : Near G r) (x : A) (y : B)

private def changeEdge (x : A) (b : B) (M : Finset (Sym2 (A ⊕ B))) (e : Sym2 (A ⊕ B)) :=
  insert (bipEdge A B (x,b)) (M.erase e)

private lemma change_spec {a : A} {b : B} {M : Finset (Sym2 (A ⊕ B))}
    (hM : IsMatching G M) (hx : Sum.inl x ∈ free M) (hy : Sum.inr y ∈ free M)
    (he : bipEdge A B (a,b) ∈ M) (he' : G.Adj (.inl x) (.inr b)) :
    let N := changeEdge x b M (bipEdge A B (a,b))
    IsMatching G N ∧ N.card = M.card ∧
      Sum.inr y ∈ free N ∧ Sum.inl a ∈ free N := by
  have ha : a ≠ x := fun hax =>
    mem_free.mp hx _ he (inl_mem_bipEdge.mpr hax.symm)
  have hb : y ≠ b := fun hyb =>
    mem_free.mp hy _ he (inr_mem_bipEdge.mpr hyb)
  have old := hM.insertable_erase he
  have new : Insertable G (M.erase (bipEdge A B (a,b))) (bipEdge A B (x,b)) :=
    insertable_mk.mpr ⟨he',mem_free.mpr fun _ h => mem_free.mp hx _ (mem_of_mem_erase h),
      old.2 (inr_mem_bipEdge.mpr rfl)⟩
  refine ⟨new.isMatching (hM.mono (erase_subset _ _)),?_,?_,?_⟩
  · rw [changeEdge,card_insert_of_notMem new.notMem,card_erase_of_mem he]
    exact Nat.sub_add_cancel (card_pos.mpr ⟨_,he⟩)
  · rw [changeEdge,free_insert]
    exact mem_sdiff.mpr ⟨mem_free.mpr fun _ h => mem_free.mp hy _ (mem_of_mem_erase h),
      fun hu => hb (inr_mem_bipEdge.mp (Sym2.mem_toFinset.mp hu))⟩
  · rw [changeEdge,free_insert]
    exact mem_sdiff.mpr ⟨old.2 (inl_mem_bipEdge.mpr rfl),
      fun hu => ha (inl_mem_bipEdge.mp (Sym2.mem_toFinset.mp hu))⟩

private lemma recover {M : Finset (Sym2 (A ⊕ B))} {b : B} {e : Sym2 (A ⊕ B)}
    (hx : Sum.inl x ∈ free M) (he : e ∈ M) :
    insert e ((changeEdge x b M e).erase (bipEdge A B (x,b))) = M := by
  have hn : bipEdge A B (x,b) ∉ M.erase e := fun hu =>
    mem_free.mp hx _ (mem_of_mem_erase hu) (inl_mem_bipEdge.mpr rfl)
  rw [changeEdge,erase_insert hn,insert_erase he]

abbrev PairVacant (G : SimpleGraph (A ⊕ B)) (t : ℕ) (x : A) (y : B) :=
  {M : SizedMatching G t // Sum.inl x ∈ free M.val ∧ Sum.inr y ∈ free M.val}

abbrev RightVacant (G : SimpleGraph (A ⊕ B)) (t : ℕ) (y : B) :=
  {M : SizedMatching G t // Sum.inr y ∈ free M.val}

private abbrev Source (h : Near G r) (t : ℕ) (x : A) (y : B) :=
  Σ M : PairVacant G t x y,
    {e : ↥M.1.1 // G.Adj (.inl x) (.inr (h.ends M.1.2.1 e).2)}

private abbrev Target (G : SimpleGraph (A ⊕ B)) (t : ℕ) (y : B) :=
  Σ M : RightVacant G t y, {a : A // Sum.inl a ∈ free M.1.1}

private def send (p : Source h t x y) : Target G t y := by
  let ab := h.ends p.1.1.2.1 p.2.1
  let N := changeEdge x ab.2 p.1.1.1 p.2.1.1
  have hN : IsMatching G N ∧ N.card = t ∧ Sum.inr y ∈ free N ∧ Sum.inl ab.1 ∈ free N := by
    have hu : bipEdge A B ab ∈ p.1.1.1 := (h.edge_eq p.1.1.2.1 p.2.1).symm ▸ p.2.1.2
    have hh := change_spec x y p.1.1.2.1 p.1.2.1 p.1.2.2 hu p.2.2
    change IsMatching G (changeEdge x ab.2 p.1.1.1 (bipEdge A B ab)) ∧
      (changeEdge x ab.2 p.1.1.1 (bipEdge A B ab)).card = p.1.1.1.card ∧
      Sum.inr y ∈ free (changeEdge x ab.2 p.1.1.1 (bipEdge A B ab)) ∧
      Sum.inl ab.1 ∈ free (changeEdge x ab.2 p.1.1.1 (bipEdge A B ab)) at hh
    have hg : bipEdge A B ab = p.2.1.1 := h.edge_eq p.1.1.2.1 p.2.1
    rw [hg,p.1.1.2.2] at hh
    exact hh
  exact ⟨⟨⟨N,hN.1,hN.2.1⟩,hN.2.2.1⟩,⟨ab.1,hN.2.2.2⟩⟩

private lemma send_injective : Function.Injective (send (t := t) h x y) := by
  intro p q he
  let a := h.ends p.1.1.2.1 p.2.1
  let b := h.ends q.1.1.2.1 q.2.1
  have hl : a.1 = b.1 := congrArg (fun z => z.2.1) he
  have hm : changeEdge x a.2 p.1.1.1 p.2.1.1 =
      changeEdge x b.2 q.1.1.1 q.2.1.1 := congrArg (fun z => z.1.1.1) he
  have hr : a.2 = b.2 := by
    have he1 : bipEdge A B (x,a.2) ∈ (send h x y p).1.1.1 := mem_insert_self _ _
    have he2 : bipEdge A B (x,b.2) ∈ (send h x y p).1.1.1 := he.symm ▸
      (show bipEdge A B (x,b.2) ∈ (send h x y q).1.1.1 from mem_insert_self _ _)
    have hu := (send h x y p).1.1.2.1.eq_of_incident he1 he2
      (inl_mem_bipEdge.mpr rfl) (inl_mem_bipEdge.mpr rfl)
    exact (Prod.mk.inj ((bipEdge A B).injective hu)).2
  have heq : p.2.1.1 = q.2.1.1 := (h.edge_eq _ p.2.1).symm.trans
    ((congrArg (bipEdge A B) (Prod.ext hl hr)).trans (h.edge_eq _ q.2.1))
  have hM : p.1.1.1 = q.1.1.1 := by
    calc
      _ = insert p.2.1.1 ((changeEdge x a.2 p.1.1.1 p.2.1.1).erase (bipEdge A B (x,a.2))) :=
        (recover x p.1.2.1 p.2.1.2).symm
      _ = _ := by rw [hm,hr,heq,recover x q.1.2.1 q.2.1.2]
  have h1 : p.1 = q.1 := Subtype.ext (Subtype.ext hM)
  rcases p with ⟨p,e⟩
  rcases q with ⟨q,f⟩
  dsimp only at h1 heq
  subst q
  exact congrArg (Sigma.mk p) (Subtype.ext (Subtype.ext heq))

include h
theorem switch_bound (t : ℕ) :
    (t-r) * Nat.card (PairVacant G t x y) ≤
      (Fintype.card A-t) * Nat.card (RightVacant G t y) := by
  classical
  have hi := Nat.card_le_card_of_injective (send (t := t) h x y) (send_injective h x y)
  rw [Nat.card_sigma,Nat.card_sigma] at hi
  refine le_trans ?_ (hi.trans ?_)
  · rw [Nat.card_eq_fintype_card,mul_comm,← card_univ,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro M _
    simpa only [M.1.2.2] using h.choices M.1.2.1 x
  · rw [Nat.card_eq_fintype_card,mul_comm,← card_univ (α := RightVacant G t y),
      ← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro M _
    have he := h.card_left M.1.2.1
    rw [M.1.2.2] at he
    omega

#print axioms switch_bound
end KiwiLean.R552.Profile.Near
