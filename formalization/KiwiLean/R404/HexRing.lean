import KiwiLean.R404.HexLayer

/-! # Connectivity of triangular-lattice rings and radial segments -/
namespace KiwiLean.R404.Triangular.Switch.Wire
open Set Function

def ringAt (r : ℕ) := {q | hexRad q = r}

theorem walk_side (i : Fin 6) {r t : ℕ} (ht : t ≤ r) :
    Walk (ringAt r) (side i r 0) (side i r t) := by
  induction t with
  | zero => exact Walk.refl (side_rad i ht)
  | succ t ih => exact (ih (by omega)).tail (side_step i r t) (side_rad i ht)

theorem walk_corner (i : Fin 6) (r : ℕ) :
    Walk (ringAt r) (side 0 r 0) (side i r 0) := by
  have next (j : Fin 6) : Walk (ringAt r) (side j r 0) (side (j+1) r 0) := by
    rw [← side_next]
    exact walk_side _ le_rfl
  have h1 := next 0
  have h2 := h1.trans (next 1)
  have h3 := h2.trans (next 2)
  have h4 := h3.trans (next 3)
  have h5 := h4.trans (next 4)
  fin_cases i
  · exact Walk.refl (side_rad _ (Nat.zero_le _))
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem walk_ring {r : ℕ} (hr : 0 < r) {q p : Site} (h : hexRad q = r) (g : hexRad p = r) :
    Walk (ringAt r) q p := by
  obtain ⟨i,t,ht,rfl⟩ := side_exists h hr
  obtain ⟨j,s,hs,rfl⟩ := side_exists g hr
  exact ((walk_corner i r).trans (walk_side i ht.le)).symm.trans
    ((walk_corner j r).trans (walk_side j hs.le))

abbrev ray (i : Fin 4) := Fin.castLE (by decide : 4 ≤ 6) i

def spoke (r : ℕ) (i : Fin 4) :=
  {q | ∃ t : ℕ, 1 ≤ t ∧ t ≤ r ∧ side (ray i) t 0 = q}

theorem spoke_disjoint (r : ℕ) : Pairwise (fun i j => Disjoint (spoke r i) (spoke r j)) := by
  intro i j ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,ht,_,rfl⟩ ⟨s,hs,_,e⟩
  have h := congrArg hexRad e
  rw [side_rad _ (Nat.zero_le _),side_rad _ (Nat.zero_le _)] at h
  subst s
  exact ne (Fin.ext (congrArg (@Fin.val 6) (side_inj ht ht e.symm).1))

theorem walk_spoke {r : ℕ} (hr : 1 ≤ r) (i : Fin 4) :
    Walk (spoke r i) (Clock.neighbor (ray i)) (side (ray i) r 0) := by
  induction r,hr using Nat.le_induction with
  | base =>
    rw [corner]
    exact Walk.refl ⟨1,le_rfl,le_rfl,corner _⟩
  | succ r hr ih =>
    have inc : spoke r i ⊆ spoke (r+1) i := by
      rintro q ⟨t,a,b,e⟩
      exact ⟨t,a,b.trans (Nat.le_succ _),e⟩
    exact (Walk.mono inc ih).tail (adjacent_symm (side_in _ _ _ _ (Or.inl rfl)))
      ⟨_,by omega,le_rfl,rfl⟩

theorem uncut (Z : Finset Site) (small : Z.card < 4) (V : Fin 4 → Set Site)
    (dis : Pairwise fun i j => Disjoint (V i) (V j)) : ∃ i, ∀ q ∈ V i, q ∉ Z := by
  by_contra! h
  choose q mem hit using h
  have inj : Injective q := by
    intro i j e
    by_contra ne
    exact Set.disjoint_left.mp (dis ne) (mem i) (e.symm ▸ mem j)
  have le := Fintype.card_le_of_injective (fun i => (⟨q i,hit i⟩ : ↥Z))
    (fun _ _ h => inj (congrArg Subtype.val h))
  simp at le
  omega

end KiwiLean.R404.Triangular.Switch.Wire
