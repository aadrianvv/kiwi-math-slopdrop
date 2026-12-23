import KiwiLean.S0047.SlonimBlockOrthogonality
/-! The exact Hermitian incidence form on the embedded staircase tabloids,
including its equivariance without a sign twist. A j-letter alternating bottom
block is orthogonal to the span of all compatible low-color top blocks. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl

abbrev TSpace (m : ℕ) := (tabloidOrbit m).toSubmodule
def cross (m : ℕ) (x y : TSpace m) :=
  dotProduct (pairFlip _ _ (embedding m x).val) (star (embedding m y).val)

lemma cross_add_left {m} (x z y : TSpace m) : cross m (x+z) y=cross m x y+cross m z y := by
  simp [cross,add_dotProduct]
lemma cross_add_right {m} (x y z : TSpace m) : cross m x (y+z)=cross m x y+cross m x z := by
  simp [cross,dotProduct_add]
lemma cross_smul_left {m} (c : ℂ) (x y : TSpace m) : cross m (c • x) y=c*cross m x y := by
  simp [cross,smul_dotProduct]
lemma cross_smul_right {m} (c : ℂ) (x y : TSpace m) : cross m x (c • y)=star c*cross m x y := by
  simp [cross,dotProduct_smul]
lemma cross_zero_left {m} (x : TSpace m) : cross m 0 x=0 := by simp [cross]
lemma cross_zero_right {m} (x : TSpace m) : cross m x 0=0 := by simp [cross]

theorem cross_move (m : ℕ) (g : Equiv.Perm (Fin (staircase m).card)) (x y : TSpace m) :
    cross m ((tabloidOrbit m).toRepresentation g x) y = cross m x ((tabloidOrbit m).toRepresentation g⁻¹ y) := by
  let R := (tabloidOrbit m).toRepresentation
  have E (k : Equiv.Perm (Fin (staircase m).card)) (a : TSpace m) :
      (embedding m (signTwist R k a)).val=wordRep _ _ k (embedding m a).val :=
    congrArg Subtype.val (LinearMap.congr_fun ((embedding m).isIntertwining' k) a)
  have he : cross m (signTwist R g x) y = cross m x (signTwist R g⁻¹ y) := by
    unfold cross
    rw [E,E,(pairFlip _ _).isIntertwining,wordPair_move,wordRep_star]
  change cross m (signC g • R g x) y=cross m x (signC g⁻¹ • R g⁻¹ y) at he
  rw [cross_smul_left,cross_smul_right,signC_inv] at he
  have hs : star (signC g)=signC g := by simp [signC_def]
  rw [hs] at he
  have hn : signC g≠0 := fun hy => by have h := signC_mul_self g; rw [hy,zero_mul] at h; exact zero_ne_one h
  exact mul_left_cancel₀ hn he

def lowTop {m j : ℕ} (u : Fin j ↪ Fin (staircase m).card) : Submodule ℂ (TSpace m) :=
  Submodule.span ℂ {y | ∃ i k, i≠k ∧ (tabloidOrbit m).toRepresentation (Equiv.swap (u i) (u k)) y=y}

theorem cross_lowTop {m j : ℕ} (u : Fin j ↪ Fin (staircase m).card) (x y : TSpace m)
    (hx : ∀ i k, i≠k → (tabloidOrbit m).toRepresentation (Equiv.swap (u i) (u k)) x= -x)
    (hy : y ∈ lowTop u) : cross m x y=0 := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,k,hi,hy⟩ := hy
    have H := cross_move m (Equiv.swap (u i) (u k)) x y
    rw [hx i k hi,Equiv.swap_inv,hy,←neg_one_smul ℂ x,cross_smul_left,neg_one_mul] at H
    exact CharZero.neg_eq_self_iff.mp H
  | zero => exact cross_zero_right x
  | add y z _ _ hy hz => rw [cross_add_right,hy,hz,add_zero]
  | smul c y _ hy => rw [cross_smul_right,hy,mul_zero]

/-- Every image of words in fewer than j colors under a map locally equivariant
at the chosen j positions belongs to the actual low top span. -/
theorem lowTop_of_words {m j d : ℕ} (u : Fin j ↪ Fin (staircase m).card) (hd : d<j)
    (A : WordSpace (staircase m).card d →ₗ[ℂ] TSpace m)
    (he : ∀ i k, i≠k → ∀ w, (tabloidOrbit m).toRepresentation (Equiv.swap (u i) (u k)) (A w)=
      A (wordRep _ _ (Equiv.swap (u i) (u k)) w)) (v) : A v∈lowTop u := by
  classical
  have hw (w : Fin (staircase m).card → Fin d) : A (Pi.single w 1)∈lowTop u := by
    obtain ⟨i,k,hi,hk⟩ : ∃ i k, i≠k ∧ w (u i)=w (u k) := by
      by_contra hn; push Not at hn
      have hI : Function.Injective (w ∘ u) := fun i k H => by by_contra he; exact hn i k he H
      have H := Fintype.card_le_of_injective (w ∘ u) hI; simp only [Fintype.card_fin] at H; omega
    refine Submodule.subset_span ⟨i,k,hi,?_⟩
    rw [he i k hi,wordRep_single,Equiv.swap_inv]
    congr 2; funext a
    by_cases ha : a=u i
    · subst a; simpa only [Function.comp_apply,Equiv.swap_apply_left] using hk.symm
    by_cases hb : a=u k
    · subst a; simpa only [Function.comp_apply,Equiv.swap_apply_right] using hk
    simp [ha,hb,Equiv.swap_apply_of_ne_of_ne]
  have hv : v=∑ w, v w • (Pi.single w 1 : WordSpace (staircase m).card d) := by funext w; simp [Pi.single_apply]
  rw [hv,map_sum]
  exact Submodule.sum_mem _ (fun w _=> map_smul A _ _ ▸ (lowTop u).smul_mem _ (hw w))

#print axioms cross_move
#print axioms cross_lowTop
#print axioms lowTop_of_words
end
end KiwiLean.S0047.Slonim
