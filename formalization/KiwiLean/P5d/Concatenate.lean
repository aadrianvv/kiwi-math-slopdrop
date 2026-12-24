import KiwiLean.P5d.WalkComparison

/-! A separated chain of block starts can be filled independently
in each selected block. No independence of the *events* is asserted. -/
namespace KiwiLean.P5d
open Finset
noncomputable section

variable {N M R T d : ℕ} {x : ℕ → VectorD d} {H : ℝ}

def GapStep (h : ℝ) (u v : VectorD d) := ∀ r, u r + h < v r

def Separated (N M R : ℕ) (H : ℝ) (x : ℕ → VectorD d) :=
  R ≤ chainLength (GapStep (2*H)) N (fun b ↦ walk x (M*b)) ∧
  ∀ b < N, ∀ i < M, ∀ r, |walk x (M*b+i) r - walk x (M*b) r| < H

private theorem join_lt {b c i j : ℕ} (h : b < c) (hi : i < M) :
    M*b+i < M*c+j := by
  have hh : M*(b+1) ≤ M*c := Nat.mul_le_mul_left M h
  rw [Nat.mul_succ] at hh
  omega

private theorem join_inj {b c i j : ℕ} (hi : i < M) (hj : j < M)
    (he : M*b+i = M*c+j) : b = c ∧ i = j := by
  rcases lt_trichotomy b c with h|rfl|h
  · exact (ne_of_lt (join_lt h hi) he).elim
  · exact ⟨rfl,Nat.add_left_cancel he⟩
  · exact (ne_of_lt (join_lt h hj) he.symm).elim

theorem Separated.concatenate (hs : Separated N M R H x)
    (hl : ∀ b < N, T ≤ strictLis M (shiftWord (M*b) x)) :
    R*T ≤ strictLis (N*M) x := by
  obtain ⟨s,hsub,hc,he⟩ :=
    chain_attained (GapStep (2*H)) N (fun b ↦ walk x (M*b))
  choose t ht hc' he' using
    (fun b : ℕ ↦ chain_attained StrictStep M (walk (shiftWord (M*b) x)))
  let D := s.sigma t
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun p ↦ M*p.1+p.2
  have hD (p) (hp : p ∈ D) : p.1 ∈ s ∧ p.2 ∈ t p.1 := mem_sigma.mp hp
  have hb (p) (hp : p ∈ D) : p.1 < N := mem_range.mp (hsub (hD p hp).1)
  have hi (p) (hp : p ∈ D) : p.2 < M := mem_range.mp (ht p.1 (hD p hp).2)
  have hi' : Set.InjOn f D := by
    rintro ⟨b,i⟩ hp ⟨c,j⟩ hq hpq
    have hi₁ : i < M := hi _ hp
    have hi₂ : j < M := hi _ hq
    change M*b+i = M*c+j at hpq
    obtain ⟨rfl,rfl⟩ := join_inj hi₁ hi₂ hpq
    rfl
  have hsub' : D.image f ⊆ range (N*M) := by
    intro i hi'
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi'
    rw [Nat.mul_comm N M]
    apply mem_range.mpr
    have hh := join_lt (j := 0) (hb p hp) (hi p hp)
    rw [Nat.add_zero] at hh
    exact hh
  have hchain : Chain StrictStep (walk x) (D.image f) := by
    intro i hi' j hj' hij r
    obtain ⟨⟨b,l⟩,hp,rfl⟩ := mem_image.mp hi'
    obtain ⟨⟨c,k⟩,hq,rfl⟩ := mem_image.mp hj'
    change M*b+l < M*c+k at hij
    change walk x (M*b+l) r < walk x (M*c+k) r
    rcases lt_trichotomy b c with h|rfl|h
    · have h₁ := (abs_lt.mp (hs.2 _ (hb _ hp) _ (hi _ hp) r)).2
      have h₂ := (abs_lt.mp (hs.2 _ (hb _ hq) _ (hi _ hq) r)).1
      have h₃ := hc _ (hD _ hp).1 _ (hD _ hq).1 h r
      change walk x (M*b+l) r - walk x (M*b) r < H at h₁
      change -H < walk x (M*c+k) r - walk x (M*c) r at h₂
      change walk x (M*b) r + 2*H < walk x (M*c) r at h₃
      linarith only [h₁,h₂,h₃]
    · rw [walk_cut,walk_cut]
      exact add_lt_add_right (hc' b _ (hD _ hp).2 _ (hD _ hq).2
        (Nat.lt_of_add_lt_add_left hij) r) _
    · exact (not_lt_of_ge (join_lt h (hi _ hq)).le hij).elim
  refine le_trans ?_ (le_optimum hsub' hchain)
  rw [card_image_of_injOn hi']
  calc
    _ ≤ s.card*T := Nat.mul_le_mul_right _ (hs.1.trans_eq he.symm)
    _ = ∑ _b ∈ s, T := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ b ∈ s, (t b).card := sum_le_sum (fun b h ↦
      (hl b (mem_range.mp (hsub h))).trans_eq (he' b).symm)
    _ = D.card := (card_sigma _ _).symm

#print axioms Separated.concatenate
end
end KiwiLean.P5d
