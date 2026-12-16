import KiwiLean.R552.BlockCompletions

/-!
# Numbering the two-element orbits of an involution

This turns a fixed-point-free involution on 2q labels into the paired
coordinates of the literal reference graph, without choosing an order
on the original vertex type.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Rounding

variable {C : Type*} [Fintype C] {q d : ℕ}

theorem opposite_index (o : C → C) (hi : Function.Involutive o) (hf : ∀ c, o c ≠ c)
    (hc : Fintype.card C = 2*q) :
    ∃ e : C ≃ Fin q × Bool, ∀ c, e (o c) = ((e c).1, !(e c).2) := by
  let r := Fintype.equivFin C
  let A := { c : C // r c < r (o c) }
  let f (z : A × Bool) : C := if z.2 then o z.1.1 else z.1.1
  have hn (a b : A) : o a.1 ≠ b.1 := by
    intro he
    have hh := b.2
    rw [← he,hi a.1] at hh
    exact (lt_asymm a.2 hh)
  have h1 : Function.Injective f := by
    rintro ⟨a,x⟩ ⟨b,y⟩ he
    cases x <;> cases y <;> simp only [f,Bool.false_eq_true,ite_false,ite_true] at he
    · rw [Subtype.ext he]
    · exact False.elim (hn b a he.symm)
    · exact False.elim (hn a b he)
    · rw [Subtype.ext (hi.injective he)]
  have h2 : Function.Surjective f := by
    intro c
    rcases lt_or_gt_of_ne (show r c ≠ r (o c) from fun e => hf c (r.injective e.symm)) with h | h
    · exact ⟨(⟨c,h⟩,false),rfl⟩
    · refine ⟨(⟨o c,by rwa [hi c]⟩,true),hi c⟩
  let b := Equiv.ofBijective f ⟨h1,h2⟩
  have hA : Fintype.card A = q := by
    have he := Fintype.card_congr b
    rw [Fintype.card_prod,Fintype.card_bool] at he
    omega
  let k : A ≃ Fin q := Fintype.equivOfCardEq (by rw [hA,Fintype.card_fin])
  refine ⟨b.symm.trans (k.prodCongr (Equiv.refl Bool)),?_⟩
  intro c
  obtain ⟨⟨a,x⟩,rfl⟩ := b.surjective c
  have hs : o (b (a,x)) = b (a,!x) := by
    change o (f _) = f _
    cases x <;> simp [f,hi _]
  rw [hs]
  simp

def slots (q d : ℕ) : ((Fin q × Bool) × Fin d) ≃ BlockVertices q d where
  toFun p := (p.1.1, if p.1.2 then Sum.inr p.2 else Sum.inl p.2)
  invFun p := Sum.elim (fun i => ((p.1,false),i)) (fun i => ((p.1,true),i)) p.2
  left_inv := by rintro ⟨⟨a,_|_⟩,b⟩ <;> rfl
  right_inv := by rintro ⟨a,b|b⟩ <;> rfl

theorem block_slots (o : C → C) (hi : Function.Involutive o) (hf : ∀ c, o c ≠ c)
    (hc : Fintype.card C = 2*q) (d : ℕ) :
    ∃ e : C × Fin d ≃ BlockVertices q d, ∀ u v, o u.1 = v.1 →
      (blockGraph q d).Adj (e u) (e v) := by
  obtain ⟨b,hb⟩ := opposite_index o hi hf hc
  refine ⟨(b.prodCongr (Equiv.refl (Fin d))).trans (slots q d),?_⟩
  rintro ⟨c,i⟩ ⟨a,j⟩ he
  change o c = a at he
  subst a
  change (blockGraph q d).Adj (slots q d (b c,i)) (slots q d (b (o c),j))
  rw [hb]
  rcases b c with ⟨n,_|_⟩ <;> simp [slots,blockGraph,sameIndex,completeBipartiteGraph_adj]

#print axioms block_slots
end KiwiLean.R552.Rounding
