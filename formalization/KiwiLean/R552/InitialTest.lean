import KiwiLean.R552.InitialTail

/-!
# Backward propagation of an admissible local test

The constant coordinate of the next test is at least 10D times the
old constant. Its tail budget is at most 2D plus 4D/3 times the same
coordinate. This closes the norm invariant and gives strict descent.
-/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552.Initial

variable {D : ℕ} {h : ℕ → ℝ} {C : ℝ}

structure Good (D : ℕ) (h : ℕ → ℝ) : Prop where
  pos : 0 < h 0
  anti : Antitone h
  decomp : ∃ g, Tail D g (h 0/3) ∧ ∀ r ≤ D, h r = h 0 + g r

def test (D : ℕ) (h : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((D:ℝ)+1)*h 0 - ((D:ℝ)+1-r)*h r

def Step (D : ℕ) (h : ℕ → ℝ) (C : ℝ) (k : ℕ → ℝ) : Prop :=
  ∀ r ≤ D+1, test D k r = C * h 0 * r - (r:ℝ)*(↑(r-1):ℝ)*h (r-1)

lemma good_one (D : ℕ) : Good D (fun _ => 1) :=
  ⟨zero_lt_one, antitone_const, fun _ => 0, Tail.empty.mono (by norm_num),fun _ _ => by simp⟩

lemma test_one (D : ℕ) : test D (fun _ => 1) = fun r : ℕ => (r:ℝ) := by
  ext r
  simp [test]

lemma Good.advance (hh : Good D h) (hd : 0 < D) (hc : 11*(D:ℝ) ≤ C) :
    ∃ k, Good D k ∧ (∀ r < D, k (r+1) < k r) ∧ Step D h C k := by
  obtain ⟨g,hg,he⟩ := hh.decomp
  obtain ⟨v,hv,ht,hb⟩ := hg.transfer
  let a := C * h 0 - D * h D
  let w (r : ℕ) := -(h 0 * tailImage D 0 r + v r)
  let k (r : ℕ) := a + w (min r D)
  have hp := hh.pos
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have ha : 10*D*h 0 ≤ a := by
    unfold a
    linarith only [mul_le_mul_of_nonneg_right hc hp.le,
      mul_le_mul_of_nonneg_left (hh.anti (Nat.zero_le D)) hd'.le]
  have hw : Tail D w (a/3) := by
    -- At j=0 the exact cost is 2D, not the general 4D upper bound.
    have hi : Tail D (tailImage D 0) (2*D) := by
      have hf := (Tail.atom (D := D) 1 (by decide) hd).scale (D:ℝ)
      rw [show tailImage D 0 = fun r => (D:ℝ)* b D 1 r by ext; simp [tailImage,strand]]
      simpa [mul_comm] using hf
    have hj := (((hi.scale (h 0)).add ht).scale (-1))
    simp only [neg_one_mul,abs_neg,abs_one,one_mul,abs_of_pos hp] at hj
    exact hj.mono (by linarith only [ha])
  have hk : k 0 = a := by simp [k,hw.at_zero]
  have hs : ∀ r < D, k (r+1) < k r := by
    intro r hr
    rw [show k (r+1) = a + w (r+1) by simp [k,min_eq_left (Nat.succ_le_of_lt hr)],
      show k r = a + w r by simp [k,min_eq_left hr.le]]
    unfold w
    rw [tailImage_zero _ hr,tailImage_zero _ hr.le]
    push_cast
    linarith only [(abs_le.mp (hb r hr)).1,hp]
  have hm : Antitone k := by
    apply antitone_nat_of_succ_le
    intro r
    by_cases hr : r < D
    · exact (hs r hr).le
    · simp [k,min_eq_right (by omega : D ≤ r+1),min_eq_right (by omega : D ≤ r)]
  refine ⟨k,⟨by rw [hk]; exact lt_of_lt_of_le (by positivity) ha,hm,w,by rw [hk]; exact hw,?_⟩,
    hs,?_⟩
  · intro r hr
    rw [hk]
    simp [k,min_eq_left hr]
  intro r hr
  rcases Nat.eq_or_lt_of_le hr with hr'|hr'
  · subst r
    rw [test,hk,Nat.add_sub_cancel]
    push_cast
    unfold a
    ring
  · have hl := Nat.le_of_lt_succ hr'
    have hdiv := ((tailImage_divided (Nat.zero_le D)).scale (h 0)).add hv r hl
    simp only [b_zero,mul_one,← he D le_rfl,← he (r-1) (by omega)] at hdiv
    rw [test,hk,show k r = a + w r by simp [k,min_eq_left hl]]
    unfold a w
    linear_combination hdiv

#print axioms Good.advance
end KiwiLean.R552.Initial
