import KiwiLean.R411.DifferenceSigns

/-! # Iterated finite-difference sign counts -/
noncomputable section
namespace KiwiLean.R411.Collar
open Set Filter

variable {f : ℝ → ℝ} {a s l ε : ℝ} {m n : ℕ} {hs : List ℝ}

theorem continuous_fd (hf : Continuous f) (hs : List ℝ) : Continuous (fd hs f) := by
  induction hs with
  | nil => exact hf
  | cons h hs ih => exact ih.sub (ih.comp (continuous_id.add continuous_const))

theorem fd_left (hf : ∀ᶠ t in atBot, f t = a) (hh : hs ≠ []) :
    ∀ᶠ t in atBot, fd hs f t = 0 := by
  induction hs with
  | nil => contradiction
  | cons h hs ih =>
    have ht : Tendsto (fun x : ℝ => x+h) atBot atBot :=
      tendsto_atBot_add_const_right _ _ tendsto_id
    by_cases hz : hs = []
    · subst hs
      filter_upwards [hf,ht.eventually hf] with x hx hx'
      simp only [fd,hx,hx',sub_self]
    specialize ih hz
    filter_upwards [ih,ht.eventually ih] with x hx hx'
    rw [fd,hx,hx',sub_self]

theorem fd_right (hp : Positive hs) (hf : ∀ t ∈ Icc l (l+hs.sum), f t = 0) :
    fd hs f l = 0 := by
  induction hs generalizing l with
  | nil => exact hf l (by simp)
  | cons h hs ih =>
    have hh := hp h (by simp)
    have hp' : Positive hs := fun x hx => hp _ (List.mem_cons_of_mem _ hx)
    change fd hs f l - fd hs f (l+h) = 0
    rw [ih (l := l) hp',ih (l := l+h) hp',sub_zero]
    · intro t ht
      exact hf t ⟨by linarith [ht.1],by rw [List.sum_cons]; linarith [ht.2]⟩
    · intro t ht
      exact hf t ⟨ht.1,by rw [List.sum_cons]; linarith [ht.2]⟩

theorem Signal.iterate (h : Signal f s l (m+n)) (hf : Continuous f) (hε : 0 < ε) :
    ∃ hs : List ℝ, Positive hs ∧ hs.length = n ∧ hs.sum < ε ∧ Signal (fd hs f) s l m := by
  induction n generalizing m with
  | zero => exact ⟨[],by simp [Positive],rfl,by simpa,by simpa [fd]⟩
  | succ n ih =>
    obtain ⟨hs,hp,hl,hu,hh⟩ := ih (m := m+1) (by rwa [show m+1+n = m+(n+1) by omega])
    obtain ⟨r,hr,ht⟩ := hh.drops.choose (continuous_fd hf hs) (sub_pos.mpr hu)
    exact ⟨r::hs,by simpa [Positive] using And.intro hr.1 hp,by simp [hl],
      by rw [List.sum_cons]; linarith [hr.2],ht⟩

theorem Signal.expand (h : Signal f s l (m+1)) (hf : Continuous f)
    (hε : 0 < ε) (hl : ∀ᶠ t in atBot, f t = a)
    (hr : ∀ t ∈ Icc l (l+ε), f t = 0) (n : ℕ) :
    ∃ hs : List ℝ, Positive hs ∧ hs.length = n+1 ∧ hs.sum < ε ∧
      Signal (fd hs f) (s*(-1)^n) l (m+n+1) := by
  induction n with
  | zero =>
    obtain ⟨r,hr,ht⟩ := (h.right (hr l ⟨le_rfl,by linarith⟩)).choose hf hε
    refine ⟨[r],by simpa [Positive] using hr.1,rfl,by simpa using hr.2,?_⟩
    simpa [fd]
  | succ n ih =>
    obtain ⟨hs,hp,hlen,hu,hh⟩ := ih
    have hz := fd_right hp (l := l) (f := f)
      (fun t ht => hr t ⟨ht.1,by linarith [ht.2]⟩)
    have hz' := fd_left hl (hs := hs) (by intro h; simp [h] at hlen)
    obtain ⟨r,hr,ht⟩ := (hh.both hz hz').choose (continuous_fd hf hs) (sub_pos.mpr hu)
    refine ⟨r::hs,by simpa [Positive] using And.intro hr.1 hp,by simp [hlen],
      by rw [List.sum_cons]; linarith [hr.2],?_⟩
    rw [show s*(-1:ℝ)^(n+1) = -(s*(-1)^n) by rw [pow_succ]; ring,
      show m+(n+1)+1 = m+n+2 by omega]
    exact ht

theorem fd_shift (hs : List ℝ) (hh : hs ≠ []) (f : ℝ → ℝ) (a : ℝ) :
    fd hs (fun t => f t-a) = fd hs f := by
  induction hs with
  | nil => contradiction
  | cons h hs ih =>
    by_cases hz : hs = []
    · subst hs
      funext t
      simp [fd]
    funext t
    rw [fd,ih hz,fd]

#print axioms Signal.expand
#print axioms Signal.iterate
end KiwiLean.R411.Collar
