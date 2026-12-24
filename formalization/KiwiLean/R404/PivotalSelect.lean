import KiwiLean.R404.TriangularClockThreads

/-! A cyclic transversal of four angular gaps, rooted so that the
first arm after the cut has the prescribed open colour. -/
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Real
noncomputable section
set_option autoImplicit false

def advanceAngle (s t : ℝ) := if s < t then t-s else t-s+2*Real.pi

private theorem cut_bounds {s x : ℝ} (hs : s ∈ Ioc 0 (2*π)) (hx : x ∈ Ioc 0 (2*π))
    (h : x ≠ s) : advanceAngle s x ∈ Ioo 0 (2*π) := by
  obtain ⟨a,b⟩ := hs
  obtain ⟨c,d⟩ := hx
  unfold advanceAngle
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_right h.not_gt]; constructor <;> linarith
  rw [ite_eq_left h]; constructor <;> linarith

private theorem cut_lt {s x y : ℝ} (hx : x ∈ Ioc 0 (2*π)) (hy : y ∈ Ioc 0 (2*π))
    (h : (s < x ∧ x < y) ∨ (x < y ∧ y < s) ∨ (s < x ∧ y < s)) :
    advanceAngle s x < advanceAngle s y := by
  obtain ⟨a,b⟩ := hx
  obtain ⟨c,d⟩ := hy
  unfold advanceAngle
  rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> split_ifs <;> linarith

theorem angular_select (T : Finset ℝ) (f : Fin 4 → ℝ) (ord : StrictMono f)
    (pos : ∀ i, f i ∈ Set.Ioc 0 (2*Real.pi)) (range : ∀ s ∈ T, s ∈ Set.Ioc 0 (2*Real.pi))
    (gap : ∀ i j, i < j → (∃ s ∈ T, f i < s ∧ s < f j) ∧ (∃ s ∈ T, s < f i ∨ f j < s))
    (w : Bool) :
    ∃ s ∈ T, ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, ∃ σ : Equiv.Perm (Fin 4),
      (∀ i, Clock.parityColor w (σ i) = Clock.parityColor true i) ∧
      advanceAngle s (f (σ 0)) ∈ Set.Ioo 0 (advanceAngle s a) ∧
      advanceAngle s (f (σ 1)) ∈ Set.Ioo (advanceAngle s a) (advanceAngle s b) ∧
      advanceAngle s (f (σ 2)) ∈ Set.Ioo (advanceAngle s b) (advanceAngle s c) ∧
      advanceAngle s (f (σ 3)) ∈ Set.Ioo (advanceAngle s c) (2*Real.pi) := by
  obtain ⟨a,ha,a₀,a₁⟩ := (gap 0 1 (by decide)).1
  obtain ⟨b,hb,b₁,b₂⟩ := (gap 1 2 (by decide)).1
  obtain ⟨c,hc,c₂,c₃⟩ := (gap 2 3 (by decide)).1
  obtain ⟨s,hs,wrap⟩ := (gap 0 3 (by decide)).2
  have lt := ord (show (0:Fin 4) < 3 by decide)
  have ra := range a ha
  have rb := range b hb
  have rc := range c hc
  have rs := range s hs
  cases w with
  | true =>
    refine ⟨s,hs,a,ha,b,hb,c,hc,Equiv.refl _,fun _ => rfl,
      ⟨(cut_bounds rs (pos 0) ?_).1,cut_lt (pos 0) ra ?_⟩,
      ⟨cut_lt ra (pos 1) ?_,cut_lt (pos 1) rb ?_⟩,
      ⟨cut_lt rb (pos 2) ?_,cut_lt (pos 2) rc ?_⟩,
      ⟨cut_lt rc (pos 3) ?_,(cut_bounds rs (pos 3) ?_).2⟩⟩
    all_goals rcases wrap with h|h
    all_goals first | (intro eq; linarith!) | (left; constructor <;> linarith!) |
      (right; left; constructor <;> linarith!)
  | false =>
    let σ : Equiv.Perm (Fin 4) := Equiv.addRight 1
    refine ⟨a,ha,b,hb,c,hc,s,hs,σ,by decide,
      ⟨(cut_bounds ra (pos 1) a₁.ne').1,cut_lt (pos 1) rb (.inl ⟨a₁,b₁⟩)⟩,
      ⟨cut_lt rb (pos 2) (.inl ⟨a₁.trans b₁,b₂⟩),
        cut_lt (pos 2) rc (.inl ⟨(a₁.trans b₁).trans b₂,c₂⟩)⟩,
      ⟨cut_lt rc (pos 3) (.inl ⟨by linarith!,c₃⟩),cut_lt (pos 3) rs ?_⟩,
      ⟨cut_lt rs (pos 0) ?_,(cut_bounds ra (pos 0) a₀.ne).2⟩⟩
    · rcases wrap with h|h
      · exact .inr (.inr ⟨by linarith!,h.trans a₀⟩)
      exact .inl ⟨by linarith!,h⟩
    rcases wrap with h|h
    · exact .inr (.inl ⟨h,a₀⟩)
    exact .inr (.inr ⟨by linarith!,a₀⟩)

#print axioms angular_select
end
end KiwiLean.R404.Triangular.PivotalAngle
