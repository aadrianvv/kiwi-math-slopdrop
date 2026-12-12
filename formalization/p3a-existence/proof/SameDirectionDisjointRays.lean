import AffineCellSparsityHandoff

namespace KiwiLean.P3a
open scoped BigOperators Classical

def onLatticeRay {σ : Type*} (w v x : σ→ℕ) : Prop := ∃ k : ℕ,x=w+k • v

theorem onLatticeRay_trans {σ : Type*} {w v x y : σ→ℕ}
    (h₁ : onLatticeRay w v x) (h₂ : onLatticeRay x v y) : onLatticeRay w v y := by
  obtain ⟨k,rfl⟩ := h₁
  obtain ⟨l,rfl⟩ := h₂
  exact ⟨k+l,by rw [add_nsmul,add_assoc]⟩

theorem same_direction_ray_nested {σ : Type*} (w a v x : σ→ℕ)
    (hw : onLatticeRay w v x) (ha : onLatticeRay a v x) :
    onLatticeRay w v a ∨ onLatticeRay a v w := by
  obtain ⟨k,hk⟩ := hw
  obtain ⟨l,hl⟩ := ha
  have H := hk.symm.trans hl
  rcases le_total l k with h | h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_nsmul,←add_assoc,add_right_comm w] at H
    exact Or.inl ⟨t,(add_right_cancel H).symm⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_nsmul,←add_assoc,add_right_comm a] at H
    exact Or.inr ⟨t,add_right_cancel H⟩

theorem strictly_before_ray_sum {σ : Type*} [Fintype σ] {w v x : σ→ℕ}
    (h : onLatticeRay w v x) (hne : w≠x) :
    (∑ i,w i)<∑ i,x i := by
  obtain ⟨k,rfl⟩ := h
  have H : ∃ i,(k • v) i≠0 := by
    by_contra! h
    apply hne
    have H : k • v=0 := funext h
    rw [H,add_zero]
  obtain ⟨i,hi⟩ := H
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  exact Nat.lt_add_of_pos_right (Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,Finset.mem_univ _,Nat.pos_of_ne_zero hi⟩)

noncomputable def minimalRayAnchors {σ : Type*} (B : Finset (σ→ℕ)) (v : σ→ℕ) :
    Finset (σ→ℕ) :=
  B.filter (fun w => ∀ a∈B,onLatticeRay a v w → a=w)

theorem mem_minimalRayAnchors {σ : Type*} (B : Finset (σ→ℕ))
    (v w : σ→ℕ) : w∈minimalRayAnchors B v ↔ w∈B ∧
      ∀ a∈B,onLatticeRay a v w → a=w := by
  classical
  unfold minimalRayAnchors
  rw [Finset.mem_filter]

theorem minimalRayAnchors_cover {σ : Type*} [Fintype σ]
    (B : Finset (σ→ℕ)) (v x : σ→ℕ) :
    (∃ w∈B,onLatticeRay w v x) ↔ ∃ w∈minimalRayAnchors B v,onLatticeRay w v x := by
  classical
  constructor
  · rintro ⟨a,ha,hax⟩
    let T := B.filter (fun w => onLatticeRay w v x)
    have hT : T.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,hax⟩⟩
    let size (z : σ→ℕ) := ∑ i,z i
    obtain ⟨w,hw,hmin⟩ := Finset.exists_min_image T size hT
    obtain ⟨hwB,hwx⟩ := Finset.mem_filter.mp hw
    refine ⟨w,?_ ,hwx⟩
    rw [mem_minimalRayAnchors]
    refine ⟨hwB,?_⟩
    intro b hb hbw
    by_contra hne
    exact (not_lt_of_ge (hmin b (Finset.mem_filter.mpr ⟨hb,onLatticeRay_trans hbw hwx⟩)))
      (strictly_before_ray_sum hbw hne)
  · rintro ⟨w,hw,hwx⟩
    rw [mem_minimalRayAnchors] at hw
    exact ⟨w,hw.1,hwx⟩

theorem minimalRayAnchors_disjoint {σ : Type*}
    (B : Finset (σ→ℕ)) (v x : σ→ℕ)
    (w a : σ→ℕ) (hw : w∈minimalRayAnchors B v)
    (ha : a∈minimalRayAnchors B v) (hwx : onLatticeRay w v x) (hax : onLatticeRay a v x) :
    w=a := by
  rw [mem_minimalRayAnchors] at hw ha
  obtain ⟨hwB,hhw⟩ := hw
  obtain ⟨haB,hha⟩ := ha
  rcases same_direction_ray_nested w a v x hwx hax with h | h
  · exact hha w hwB h
  · exact (hhw a haB h).symm

#print axioms minimalRayAnchors_cover
#print axioms minimalRayAnchors_disjoint
end KiwiLean.P3a
