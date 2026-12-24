import KiwiLean.P6c.SparseSwap

/-! Complete join: integer squeeze and compressed linear-extension ranks. -/
namespace KiwiLean.P6c.Join
open Finset KiwiLean.P6a
open scoped Classical
noncomputable section

/-- Integer gap argument; no asymptotic notation. -/
theorem squeeze {A B e f p N z h l c : ℕ}
    (ha : 0 < A) (hb : 0 < B)
    (hc : c ≤ h+l) (hn : z*(c+1) < N)
    (hx : e*(h+1) ≤ A) (hy : f*(l+1) ≤ B)
    (lower : A*B ≤ p*(c+1)) (upper : N*p ≤ (N+z)*(e*f))
    (realize : h+l = c → p = e*f) :
    h+l = c ∧ h*l = 0 ∧ e*(h+1) = A ∧ f*(l+1) = B ∧ p*(c+1) = A*B := by
  let D := (h+1)*(l+1)
  have cap : e*f*D ≤ A*B := by
    calc
      _ = (e*(h+1))*(f*(l+1)) := by dsimp [D]; ring
      _ ≤ _ := Nat.mul_le_mul hx hy
  have small : D < c+2 := by
    have H : N*D*(A*B) < N*(c+2)*(A*B) := by
      calc
        _ ≤ N*D*(p*(c+1)) := Nat.mul_le_mul_left _ lower
        _ = (N*p)*(D*(c+1)) := by ring
        _ ≤ ((N+z)*(e*f))*(D*(c+1)) := Nat.mul_le_mul_right _ upper
        _ = ((N+z)*(c+1))*(e*f*D) := by ring
        _ ≤ ((N+z)*(c+1))*(A*B) := Nat.mul_le_mul_left _ cap
        _ < _ := Nat.mul_lt_mul_of_pos_right (by nlinarith only [hn]) (Nat.mul_pos ha hb)
    by_contra! bad
    exact (not_le_of_gt H) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ bad))
  have ident : D = h+l+h*l+1 := by dsimp [D]; ring
  have eq : h+l = c := by omega
  have zero : h*l = 0 := by omega
  have d : D = c+1 := by omega
  have sat : p*(c+1) = A*B := le_antisymm (by rw [realize eq, ← d]; exact cap) lower
  have prod : e*(h+1)*(f*(l+1)) = A*B := by
    calc
      _ = e*f*D := by dsimp [D]; ring
      _ = _ := by rw [d, ← realize eq, sat]
  refine ⟨eq,zero,?_,?_,sat⟩
  · apply le_antisymm hx
    by_contra! hlt
    exact (ne_of_lt ((Nat.mul_le_mul_left _ hy).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt hb))) prod
  · apply le_antisymm hy
    by_contra! hlt
    exact (ne_of_lt ((Nat.mul_le_mul_right _ hx).trans_lt
      (Nat.mul_lt_mul_of_pos_left hlt ha))) prod

abbrev Rk (V : Type) [Fintype V] [PartialOrder V] :=
  {e : V ≃ Fin (Fintype.card V) // StrictMono e}

variable {V : Type} [Fintype V] [PartialOrder V] [DecidableEq V]

theorem card_rk : Fintype.card (Rk V) = extensions V := by
  rw [← Nat.card_eq_fintype_card]
  exact rankExtension_card

omit [DecidableEq V] in
theorem rk_ext {w v : Rk V}
    (h : ∀ a b, w.val a < w.val b ↔ v.val a < v.val b) : w = v := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  apply Fin.ext
  have hs : (Iio (w.val x)).map (w.val.symm.trans v.val).toEmbedding =
      Iio (v.val x) := by
    ext i
    simp only [mem_map, mem_Iio, Equiv.toEmbedding_apply, Equiv.trans_apply]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (h _ _).mp (by simpa using hj)
    · intro hi
      exact ⟨w.val (v.val.symm i), (h _ _).mpr (by simpa using hi), by simp⟩
  simpa using congrArg Finset.card hs

omit [DecidableEq V] in
theorem rk_ext_of_imp {w v : Rk V}
    (h : ∀ a b, w.val a < w.val b → v.val a < v.val b) : w = v := by
  apply rk_ext
  intro a b
  refine ⟨h a b,fun hab ↦ ?_⟩
  rcases lt_trichotomy (w.val a) (w.val b) with h'|h'|h'
  · exact h'
  · exact False.elim (hab.ne (congrArg v.val (w.val.injective h')))
  · exact False.elim (lt_asymm hab (h b a h'))

private theorem sorted_exists {U R : Type} [Fintype U] [LinearOrder R]
    (k : U → R) (hk : Function.Injective k) :
    ∃ e : U ≃ Fin (Fintype.card U), ∀ a b, e a < e b ↔ k a < k b := by
  let _ : LinearOrder U := LinearOrder.lift' k hk
  let J := (Fintype.orderIsoFinOfCardEq U rfl).symm
  exact ⟨J.toEquiv, fun _ _ ↦ J.lt_iff_lt⟩

omit [DecidableEq V] in
theorem restrict_exists (S : Finset V) (w : Rk V) :
    ∃ f : Rk ↥S, ∀ a b : ↥S, f.val a < f.val b ↔ w.val a.val < w.val b.val := by
  obtain ⟨f,h⟩ := sorted_exists (fun x : ↥S ↦ w.val x.val)
    (fun _ _ h ↦ Subtype.ext (w.val.injective h))
  exact ⟨⟨f, fun a b hab ↦ (h a b).mpr (w.property hab)⟩, h⟩

def part (S : Finset V) (w : Rk V) : Rk ↥S := (restrict_exists S w).choose

omit [DecidableEq V] in
theorem part_lt (S : Finset V) (w : Rk V) (a b : ↥S) :
    (part S w).val a < (part S w).val b ↔ w.val a.val < w.val b.val :=
  (restrict_exists S w).choose_spec a b

def blocks (C : Finset V) (w : Rk V) : Rk ↥C × Rk ↥(Cᶜ) :=
  (part C w, part Cᶜ w)

/-- Determine all global comparisons from both restrictions and the cross signs. -/
theorem blocks_ext (C : Finset V) {w v : Rk V} (h : blocks C w = blocks C v)
    (cross : ∀ (i : ↥C) (j : ↥(Cᶜ)), w.val j.val < w.val i.val ↔
      v.val j.val < v.val i.val) : w = v := by
  have hc : part C w = part C v := congrArg Prod.fst h
  have hl : part Cᶜ w = part Cᶜ v := congrArg Prod.snd h
  apply rk_ext_of_imp
  intro a b hab
  by_cases ha : a ∈ C
  · by_cases hb : b ∈ C
    · apply (part_lt C v ⟨a,ha⟩ ⟨b,hb⟩).mp
      rw [← hc]
      exact (part_lt C w _ _).mpr hab
    · apply lt_of_le_of_ne
      · exact le_of_not_gt (fun ba ↦ lt_asymm hab
          ((cross ⟨a,ha⟩ ⟨b,mem_compl.mpr hb⟩).mpr ba))
      · exact fun he ↦ hab.ne (congrArg w.val (v.val.injective he))
  · by_cases hb : b ∈ C
    · exact (cross ⟨b,hb⟩ ⟨a,mem_compl.mpr ha⟩).mp hab
    · apply (part_lt Cᶜ v ⟨a,mem_compl.mpr ha⟩ ⟨b,mem_compl.mpr hb⟩).mp
      rw [← hl]
      exact (part_lt Cᶜ w _ _).mpr hab

end
end KiwiLean.P6c.Join

#print axioms KiwiLean.P6c.Join.squeeze
#print axioms KiwiLean.P6c.Join.blocks_ext
