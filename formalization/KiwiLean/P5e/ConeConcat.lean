import KiwiLean.P5e.ConeBuffer

/-! A buffered chain of block starts can be filled independently
in each selected block. No independence of the *events* is asserted. -/
namespace KiwiLean.P5e.KOrder
open Finset KiwiLean.P5d KiwiLean.P5e.Squash
noncomputable section

variable {N M R T d : ℕ} {x : ℕ → VectorD d} {H : ℝ} {K : Set (VectorD d)} {v : VectorD d}

def Blocks (K : Set (VectorD d)) (v : VectorD d) (N M R : ℕ) (H : ℝ) (x : ℕ → VectorD d) :=
  R ≤ chainLength (Buffer K v (2*H)) N (fun b ↦ walk x (M*b)) ∧
  ∀ b < N, ∀ i < M, dist (walk x (M*b+i)) (walk x (M*b)) < H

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

theorem separated_join (hk : Pointed K) (hv : AdmitsUnit K v)
    (hs : Blocks K v N M R H x)
    (hl : ∀ b < N, T ≤ lis (interior K) M (shiftWord (M*b) x)) :
    R*T ≤ lis (interior K) (N*M) x := by
  obtain ⟨s,hsub,hc,he⟩ :=
    chain_attained (Buffer K v (2*H)) N (fun b ↦ walk x (M*b))
  choose t ht hc' he' using
    (fun b : ℕ ↦ chain_attained (Step (interior K)) M (walk (shiftWord (M*b) x)))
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
  have hchain : Chain (Step (interior K)) (walk x) (D.image f) := by
    intro i hi' j hj' hij
    obtain ⟨⟨b,l⟩,hp,rfl⟩ := mem_image.mp hi'
    obtain ⟨⟨c,k⟩,hq,rfl⟩ := mem_image.mp hj'
    change M*b+l < M*c+k at hij
    change Step (interior K) (walk x (M*b+l)) (walk x (M*c+k))
    rcases lt_trichotomy b c with h|rfl|h
    · have h₃ := hc _ (hD _ hp).1 _ (hD _ hq).1 h
      exact Buffer.fill h₃ hk hv (hs.2 _ (hb _ hp) _ (hi _ hp)) (hs.2 _ (hb _ hq) _ (hi _ hq))
    · rw [walk_cut,walk_cut,Step,add_sub_add_left_eq_sub]
      exact hc' b _ (hD _ hp).2 _ (hD _ hq).2 (Nat.lt_of_add_lt_add_left hij)
    · exact (not_lt_of_ge (join_lt h (hi _ hq)).le hij).elim
  refine le_trans ?_ (le_optimum hsub' hchain)
  rw [card_image_of_injOn hi']
  calc
    _ ≤ s.card*T := Nat.mul_le_mul_right _ (hs.1.trans_eq he.symm)
    _ = ∑ _b ∈ s, T := by rw [sum_const,smul_eq_mul]
    _ ≤ ∑ b ∈ s, (t b).card := sum_le_sum (fun b h ↦
      (hl b (mem_range.mp (hsub h))).trans_eq (he' b).symm)
    _ = D.card := (card_sigma _ _).symm

#print axioms separated_join
end
end KiwiLean.P5e.KOrder