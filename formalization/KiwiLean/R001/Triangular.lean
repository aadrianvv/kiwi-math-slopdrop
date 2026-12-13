import KiwiLean.R001.ActualCaps

/-! Simultaneous prescription of the lower coefficient functions, before
the cap counts are identified with a single convex graft. -/

namespace KiwiLean.R001
open Polynomial

/-- A function of the coefficient's degree and the dilation parameter. -/
abbrev Profile := ℕ → ℕ → ℚ

private def periodSpace (p : ℕ) : Submodule ℚ (ℕ → ℚ) where
  carrier := {f | f 0 = 0 ∧ Function.Periodic f p}
  zero_mem' := ⟨rfl, fun _ ↦ rfl⟩
  add_mem' := by
    intro f g hf hg
    refine ⟨by simp [hf.1,hg.1], fun k ↦ ?_⟩
    change f (k+p) + g (k+p) = f k + g k
    rw [hf.2 k, hg.2 k]
  smul_mem' := by
    intro c f hf
    refine ⟨by simp [hf.1], fun k ↦ ?_⟩
    change c * f (k+p) = c * f k
    rw [hf.2 k]

private def profileSpace (m : ℕ → ℕ) (b : ℕ) : Submodule ℚ Profile where
  carrier := {f | (∀ j, f j ∈ periodSpace (m j)) ∧ ∀ j, b ≤ j → f j = 0}
  zero_mem' := ⟨fun _ ↦ (periodSpace _).zero_mem, fun _ _ ↦ rfl⟩
  add_mem' hf hg := ⟨fun j ↦ (periodSpace _).add_mem (hf.1 j) (hg.1 j), fun j hj ↦ by
    simp [Pi.add_apply, hf.2 j hj, hg.2 j hj]⟩
  smul_mem' c _ hf := ⟨fun j ↦ (periodSpace _).smul_mem c (hf.1 j), fun j hj ↦ by
    simp [Pi.smul_apply, hf.2 j hj]⟩

/-- Strip the ordinary polynomial part from each coefficient at once. -/
def ofResidues (E : ℕ → ℚ[X]) : Profile := fun j k ↦ (E k).coeff j - (E 0).coeff j

/-- The actual weighted caps all have dimension `d`; their highest fluctuating
degree is less than the penultimate degree. -/
def lowerCapProfiles (d : ℕ) (m : ℕ → ℕ) : Set Profile :=
  {v | ∃ i < d-1, ∃ E, ActualCapData (d-i-2) i (m i) E ∧ v = ofResidues E}

private theorem nat_period_factor {p : ℕ} (hp : 0 < p) {f : ℕ → ℚ}
    (hf : f ∈ periodSpace p) :
    ∃ g : ZMod p → ℚ, centerNat p g = f := by
  have : NeZero p := ⟨hp.ne'⟩
  refine ⟨fun z ↦ f z.val, ?_⟩
  funext k
  change f ((k : ZMod p).val) - f ((0 : ZMod p).val) = f k
  rw [ZMod.val_natCast, ZMod.val_zero, hf.1, sub_zero]
  have h := hf.2.nsmul (k/p) (k%p)
  change f (k%p+(k/p)*p) = f (k%p) at h
  rw [mul_comm (k/p) p, Nat.mod_add_div] at h
  exact h.symm

private theorem residue_mem (d : ℕ) (m : ℕ → ℕ)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (i : ℕ) {E : ℕ → ℚ[X]}
    (h : ActualCapData (d-i-2) i (m i) E) : ofResidues E ∈ profileSpace m (i+1) := by
  obtain ⟨p,U,a,b,S,hp,hd,hU,ha,hcop,hep,hez,hew⟩ := h
  have hz (j : ℕ) (hj : i < j) : ofResidues E j = 0 := by
    funext k
    simp [ofResidues, hez k j hj, hez 0 j hj]
  refine ⟨fun j ↦ ?_, fun j hj ↦ hz j (by omega)⟩
  by_cases hj : j ≤ i
  · refine ⟨sub_self _, fun k ↦ ?_⟩
    obtain ⟨q,hq⟩ := hd.trans (chain j i hj)
    have hper := (show Function.Periodic E p from hep).nsmul q k
    change E (k+q*p) = E k at hper
    rw [mul_comm q p, ← hq] at hper
    simp [ofResidues, hper]
  · rw [hz j (by omega)]
    exact (periodSpace _).zero_mem

private theorem lift_degree (d : ℕ) (m : ℕ → ℕ)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (i : ℕ) (hi : i < d-1)
    {w : ℕ → ℚ} (hw : NonnegGenerated (actualCapCoefficients (d-i-2) i (m i)) w) :
    ∃ v, NonnegGenerated (lowerCapProfiles d m) v ∧ v ∈ profileSpace m (i+1) ∧ v i = w := by
  induction hw with
  | zero => exact ⟨0,.zero,(profileSpace _ _).zero_mem,rfl⟩
  | basic hw =>
    obtain ⟨E,hE,rfl⟩ := hw
    exact ⟨ofResidues E,.basic ⟨i,hi,E,hE,rfl⟩,residue_mem d m chain i hE,rfl⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨v,hv,hv',he⟩ := h₁
    obtain ⟨w,hw,hw',he'⟩ := h₂
    exact ⟨v+w,hv.add hw,(profileSpace _ _).add_mem hv' hw',by simp [he,he']⟩
  | smul hc _ hh =>
    obtain ⟨v,hv,hv',he⟩ := hh
    exact ⟨_ • v,hv.smul hc,(profileSpace _ _).smul_mem _ hv',by simp [he]⟩

private theorem lowerCaps_bound (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (b : ℕ) (hb : b ≤ d-1) (f : Profile)
    (hf : f ∈ profileSpace m b) : NonnegGenerated (lowerCapProfiles d m) f := by
  induction b generalizing f with
  | zero =>
    have he : f = 0 := funext (fun j ↦ hf.2 j (Nat.zero_le _))
    rw [he]
    exact .zero
  | succ i ih =>
    obtain ⟨g,hg⟩ := nat_period_factor (hm i) (hf.1 i)
    have hgen : NonnegGenerated (actualCapCoefficients (d-i-2) i (m i)) (f i) := by
      rw [← hg]
      exact actualCaps_complete _ _ _ (hm i) g
    obtain ⟨v,hv,hv',he⟩ := lift_degree d m chain i (by omega) hgen
    have hres : f - v ∈ profileSpace m i := by
      refine ⟨fun j ↦ (periodSpace _).sub_mem (hf.1 j) (hv'.1 j), fun j hj ↦ ?_⟩
      change f j - v j = 0
      by_cases hj' : j = i
      · subst j
        rw [he,sub_self]
      · rw [hf.2 j (by omega),hv'.2 j (by omega),sub_self]
    have h := (ih (by omega) (f-v) hres).add hv
    simpa only [sub_add_cancel] using h

/-- The nonnegative rational cone of lower caps matches the full centered
profile. Denominators can be cleared after adding other local pieces. -/
theorem lowerCaps_complete (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (f : Profile)
    (hperiod : ∀ j, Function.Periodic (f j) (m j)) (hzero : ∀ j, f j 0 = 0)
    (hhigh : ∀ j, d-1 ≤ j → f j = 0) : NonnegGenerated (lowerCapProfiles d m) f :=
  lowerCaps_bound d m hm chain (d-1) le_rfl f ⟨fun j ↦ ⟨hzero j,hperiod j⟩,hhigh⟩

/-- One positive integer scale works simultaneously for the full arbitrary
lower-degree profile, in all residue classes. Each generator is a genuine
weighted cap count, not a freely chosen coefficient at one degree. -/
theorem lowerCaps_integral (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (f : Profile)
    (hperiod : ∀ j, Function.Periodic (f j) (m j)) (hzero : ∀ j, f j 0 = 0)
    (hhigh : ∀ j, d-1 ≤ j → f j = 0) :
    ∃ (D : ℕ) (l : List (ℕ × Profile)), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ lowerCapProfiles d m) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum = (D : ℚ) • f :=
  NonnegGenerated.exists_integral_certificate
    (lowerCaps_complete d m hm chain f hperiod hzero hhigh)

/-- The lower-degree solve preserves an already fixed penultimate profile.
The initial vector can also include required full-denominator marker caps;
all initial multiplicities are scaled by the same positive integer. -/
theorem lowerCaps_integral_relative (d : ℕ) (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (chain : ∀ j i, j ≤ i → m i ∣ m j) (initial target : Profile)
    (hinit : ∀ j, Function.Periodic (initial j) (m j))
    (htarget : ∀ j, Function.Periodic (target j) (m j))
    (hiz : ∀ j, initial j 0 = 0) (htz : ∀ j, target j 0 = 0)
    (hhigh : ∀ j, d-1 ≤ j → target j = initial j) :
    ∃ (D : ℕ) (l : List (ℕ × Profile)), 0 < D ∧
      (∀ t ∈ l, t.2 ∈ lowerCapProfiles d m) ∧
      (l.map (fun t ↦ (t.1 : ℚ) • t.2)).sum + (D : ℚ) • initial = (D : ℚ) • target := by
  obtain ⟨D,l,hD,hL,he⟩ := lowerCaps_integral d m hm chain (target-initial)
    (fun j k ↦ by change target j (k+m j) - initial j (k+m j) = _
                  rw [htarget j k, hinit j k]; rfl)
    (fun j ↦ by simp [hiz j,htz j]) (fun j hj ↦ by simp [hhigh j hj])
  exact ⟨D,l,hD,hL,by rw [he, ← smul_add, sub_add_cancel]⟩

#print axioms lowerCaps_integral_relative
#print axioms lowerCaps_integral
end KiwiLean.R001
