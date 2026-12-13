import Mathlib

/-! A legal interleaving is recoverable from the inversions between its
touched positions. Positions touched at each boundary form end segments,
and those at the two ends of the same block cannot overlap. -/
namespace KiwiLean.P6b.ExactWordInversion

variable {m : ℕ → ℕ} {n : ℕ}

abbrev Slot (m : ℕ → ℕ) := Σ a : ℕ, Fin (m a)

def Inv (w : Slot m ≃ Fin n) (x y : Slot m) : Prop :=
  x.1 < y.1 ∧ w y < w x

def Left (w : Slot m ≃ Fin n) (x : Slot m) : Prop :=
  ∃ y, Inv w y x

def Right (w : Slot m ≃ Fin n) (x : Slot m) : Prop :=
  ∃ y, Inv w x y

theorem left_prefix (w : Slot m ≃ Fin n)
    (h : ∀ a, StrictMono fun i : Fin (m a) ↦ w ⟨a,i⟩)
    {a : ℕ} {i j : Fin (m a)} (hij : i ≤ j) (hj : Left w ⟨a,j⟩) :
    Left w ⟨a,i⟩ := by
  obtain ⟨y,hy,hw⟩ := hj
  exact ⟨y,hy,((h a).monotone hij).trans_lt hw⟩

theorem right_suffix (w : Slot m ≃ Fin n)
    (h : ∀ a, StrictMono fun i : Fin (m a) ↦ w ⟨a,i⟩)
    {a : ℕ} {i j : Fin (m a)} (hij : i ≤ j) (hi : Right w ⟨a,i⟩) :
    Right w ⟨a,j⟩ := by
  obtain ⟨y,hy,hw⟩ := hi
  exact ⟨y,hy,hw.trans_le ((h a).monotone hij)⟩

theorem ends_disjoint (w : Slot m ≃ Fin n)
    (h : ∀ x y, Inv w x y → y.1 = x.1+1) (x : Slot m) :
    ¬ (Left w x ∧ Right w x) := by
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have hc : Inv w a b := ⟨ha.1.trans hb.1,hb.2.trans ha.2⟩
  have h₁ := h a x ha
  have h₂ := h x b hb
  have h₃ := h a b hc
  omega

theorem recover (u v : Slot m ≃ Fin n)
    (hu : ∀ a, StrictMono fun i : Fin (m a) ↦ u ⟨a,i⟩)
    (hv : ∀ a, StrictMono fun i : Fin (m a) ↦ v ⟨a,i⟩)
    (h : ∀ x y, Inv u x y ↔ Inv v x y) : u = v := by
  have preserve : ∀ x y, u x < u y ↔ v x < v y := by
    rintro ⟨a,i⟩ ⟨b,j⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · have h' := h ⟨a,i⟩ ⟨b,j⟩
      simp only [Inv, hab, true_and] at h'
      have hn : (⟨a,i⟩ : Slot m) ≠ ⟨b,j⟩ :=
        fun e ↦ hab.ne (congrArg Sigma.fst e)
      rw [← not_le, ← not_le, le_iff_lt_or_eq, le_iff_lt_or_eq]
      simp only [u.injective.ne hn.symm, v.injective.ne hn.symm, or_false, h']
    · exact ((hu a).lt_iff_lt).trans ((hv a).lt_iff_lt).symm
    · simpa only [Inv,hba,true_and] using (h ⟨b,j⟩ ⟨a,i⟩)
  let f := u.symm.trans v
  have hf : StrictMono f := by
    intro x y hxy
    exact (preserve (u.symm x) (u.symm y)).mp (by simpa using hxy)
  have hg : StrictMono f.symm := by
    intro x y hxy
    exact (preserve (v.symm x) (v.symm y)).mpr (by simpa using hxy)
  ext x
  apply le_antisymm
  · have hh := hf.le_apply (x := u x)
    change u x ≤ v (u.symm (u x)) at hh
    simpa using hh
  · have hh := hg.le_apply (x := v x)
    change v x ≤ u (v.symm (v x)) at hh
    simpa using hh

theorem recover_from_touched (u v : Slot m ≃ Fin n)
    (hu : ∀ a, StrictMono fun i : Fin (m a) ↦ u ⟨a,i⟩)
    (hv : ∀ a, StrictMono fun i : Fin (m a) ↦ v ⟨a,i⟩)
    (T : Set (Slot m))
    (hU : ∀ x y, Inv u x y → x ∈ T ∧ y ∈ T)
    (hV : ∀ x y, Inv v x y → x ∈ T ∧ y ∈ T)
    (h : ∀ x ∈ T, ∀ y ∈ T, u x < u y ↔ v x < v y) : u = v := by
  apply recover u v hu hv
  intro x y
  constructor
  · intro inv
    obtain ⟨hx,hy⟩ := hU x y inv
    exact ⟨inv.1,(h y hy x hx).mp inv.2⟩
  · intro inv
    obtain ⟨hx,hy⟩ := hV x y inv
    exact ⟨inv.1,(h y hy x hx).mpr inv.2⟩

/-- In a triangle-free graph, any nonempty family of pairwise incident
edges is centered on a single vertex. -/
theorem incident_star {α : Type*} (R : α → α → Prop)
    (hs : ∀ ⦃x y⦄, R x y → R y x)
    (ht : ∀ x y z, R x y → R y z → ¬ R z x)
    (hi : ∀ x y z t, R x y → R z t → x = z ∨ x = t ∨ y = z ∨ y = t)
    {x y : α} (hxy : R x y) :
    ∃ c, ∀ a b, R a b → a = c ∨ b = c := by
  classical
  by_cases hx : ∀ a b, R a b → a = x ∨ b = x
  · exact ⟨x,hx⟩
  push Not at hx
  obtain ⟨a,b,hab,hax,hbx⟩ := hx
  have aux {a b : α} (hab : R a b) (hax : a ≠ x) (hbx : b ≠ x) :
      ∃ z, R y z ∧ z ≠ x := by
    rcases hi x y a b hxy hab with h | h | rfl | rfl
    · exact (hax h.symm).elim
    · exact (hbx h.symm).elim
    · exact ⟨b,hab,hbx⟩
    · exact ⟨a,hs hab,hax⟩
  obtain ⟨z,hyz,hzx⟩ := aux hab hax hbx
  refine ⟨y,fun a b hab ↦ ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨hay,hby⟩ := hn
  rcases hi x y a b hxy hab with rfl | rfl | h | h
  · rcases hi y z x b hyz hab with h | h | h | rfl
    · exact (hay h.symm).elim
    · exact (hby h.symm).elim
    · exact (hzx h).elim
    · exact ht x y z hxy hyz (hs hab)
  · rcases hi y z a x hyz hab with h | h | rfl | h
    · exact (hay h.symm).elim
    · exact (hby h.symm).elim
    · exact ht x y z hxy hyz hab
    · exact (hzx h).elim
  · exact hay h.symm
  · exact hby h.symm

def Edge (w : Slot m ≃ Fin n) (x y : Slot m) : Prop :=
  Inv w x y ∨ Inv w y x

/-- Two incident inversions at the same slot must go in the same color
direction. In particular any mutually incident family of inversions is
a single-boundary star, not a triangle or a two-boundary star. -/
theorem single_boundary_star (w : Slot m ≃ Fin n)
    (adj : ∀ x y, Inv w x y → y.1 = x.1+1)
    (hit : ∀ x y z t, Edge w x y → Edge w z t →
      x = z ∨ x = t ∨ y = z ∨ y = t)
    {x y : Slot m} (hxy : Edge w x y) :
    ∃ c a, (∀ z t, Edge w z t → z = c ∨ t = c) ∧
      (∀ z, Edge w c z → z.1 = a) ∧ (a = c.1+1 ∨ c.1 = a+1) := by
  have triangle : ∀ x y z, Edge w x y → Edge w y z → ¬ Edge w z x := by
    intro x y z e₁ e₂ e₃
    rcases e₁ with e₁ | e₁ <;> rcases e₂ with e₂ | e₂ <;> rcases e₃ with e₃ | e₃ <;>
      have h₁ := adj _ _ e₁ <;> have h₂ := adj _ _ e₂ <;> have h₃ := adj _ _ e₃ <;> omega
  obtain ⟨c,hc⟩ := incident_star (Edge w) (fun {_ _} h ↦ Or.symm h) triangle hit hxy
  have hs : Left w c ∨ Right w c := by
    rcases hc x y hxy with rfl | rfl
    · exact hxy.elim (fun h ↦ Or.inr ⟨y,h⟩) (fun h ↦ Or.inl ⟨y,h⟩)
    · exact hxy.elim (fun h ↦ Or.inl ⟨x,h⟩) (fun h ↦ Or.inr ⟨x,h⟩)
  rcases hs with hl | hr
  · obtain ⟨z,hz⟩ := hl
    refine ⟨c,z.1,hc,?_,Or.inr (adj _ _ hz)⟩
    intro z' h'
    rcases h' with h' | h'
    · exact (ends_disjoint w adj c ⟨⟨z,hz⟩,⟨z',h'⟩⟩).elim
    · have h₁ := adj _ _ hz
      have h₂ := adj _ _ h'
      omega
  · refine ⟨c,c.1+1,hc,?_,Or.inl rfl⟩
    intro z' h'
    exact h'.elim (adj _ _) (fun h ↦ (ends_disjoint w adj c ⟨⟨z',h⟩,hr⟩).elim)

#print axioms single_boundary_star
#print axioms recover_from_touched
#print axioms incident_star
#print axioms recover
#print axioms ends_disjoint

end KiwiLean.P6b.ExactWordInversion
