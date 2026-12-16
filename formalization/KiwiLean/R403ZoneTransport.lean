import KiwiLean.R403FiniteFan

/-! # Edge transport on a finite fan

A segment in a lower supporting face of a centrally symmetric set
reappears in its upper supporting face. Along a line of functionals,
the one-sided lexicographic maximizers then carry a fixed segment
either everywhere or nowhere.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace KiwiLean.R403.Zones

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {f g : E →L[ℝ] ℝ} {v : E}

/-- A locally constant predicate on the real line. -/
theorem constant_predicate (P : ℝ → Prop) (h : P 0)
    (hl : ∀ t, ∀ᶠ s in 𝓝 (0:ℝ), P (t+s) ↔ P t) : ∀ t, P t := by
  have he (t : ℝ) : ∀ᶠ u in 𝓝 t, P u ↔ P t := by
    have ht : Tendsto (fun u : ℝ => u-t) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using (show Continuous (fun u : ℝ => u-t) by fun_prop).tendsto t
    filter_upwards [ht.eventually (hl t)] with u hu
    simpa using hu
  have hc : IsClopen {t | P t} := by
    refine ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr ?_),isOpen_iff_mem_nhds.mpr ?_⟩
    · exact fun t ht => (he t).mono fun u hu => mt hu.mp ht
    · exact fun t ht => (he t).mono fun u hu => hu.mpr ht
  exact fun t => show t ∈ {t | P t} by rw [hc.eq_univ ⟨0,h⟩]; trivial

/-- Both endpoints of some translate of the vector belong to the set. -/
def carries (K : Set E) (v : E) := ∃ x ∈ K, x+v ∈ K

private theorem flip (hs : CentrallySymmetric K) (g : E →L[ℝ] ℝ)
    (h : carries (face K g) v) : carries (face K (-g)) v := by
  obtain ⟨c,hc⟩ := hs
  have hr {x : E} (hx : x ∈ face K g) : c+c-x ∈ face K (-g) := by
    refine ⟨(hc x).mp hx.1,fun y hy => ?_⟩
    have he := hx.2 _ ((hc y).mp hy)
    rw [map_sub] at he
    change -g y ≤ -g (c+c-x)
    rw [map_sub]
    linarith
  obtain ⟨x,hx,hx'⟩ := h
  exact ⟨_,hr hx',by rw [show c+c-(x+v)+v = c+c-x by abel]; exact hr hx⟩

private theorem flip_iff (hs : CentrallySymmetric K) (g : E →L[ℝ] ℝ) :
    carries (face K (-g)) v ↔ carries (face K g) v :=
  ⟨fun h => by simpa only [neg_neg] using flip hs (-g) h,flip hs g⟩

/-- Tracking the one-sided face avoids any genericity condition on
the line of functionals, even if it passes through the origin. -/
theorem traverse (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite)
    (hs : ∀ l, CentrallySymmetric (face K l))
    (h : carries (face (face K f) g) v) (t : ℝ) :
    carries (face (face K (f+t • g)) g) v := by
  refine constant_predicate (fun u => carries (face (face K (f+u • g)) g) v)
    (by simpa) (fun u => ?_) t
  have h₁ := eventually_nhdsWithin_iff.mp (lexicographic hc hn hf (f+u • g) g)
  have h₂ := eventually_nhdsWithin_iff.mp (lexicographic hc hn hf (f+u • g) (-g))
  have ht : Tendsto (fun s : ℝ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg : Continuous fun s : ℝ => -s).tendsto 0
  filter_upwards [h₁, ht.eventually h₂] with s hpos hneg
  rcases lt_trichotomy 0 s with hlt | rfl | hgt
  · rw [add_smul, ← add_assoc, hpos hlt, nested_const]
  · simp
  · have hh := hneg (neg_pos.mpr hgt)
    change face K (f + u • g + (-s) • (-g)) = _ at hh
    have hm : (-s) • (-g) = s • g := by ext x; simp
    rw [hm] at hh
    rw [add_smul, ← add_assoc, hh, nested_neg, flip_iff (hs _)]

theorem transport (hc : IsCompact K) (hn : K.Nonempty) (hf : (fan K).Finite)
    (hs : ∀ l, CentrallySymmetric (face K l))
    (h : carries (face K f) v)
    (hconst : ∀ x ∈ face K f, ∀ y ∈ face K f, g x = g y) :
    carries (face K g) v := by
  have he : face (face K f) (g-f) = face K f := by
    apply face_of_const
    intro x hx y hy
    change g x - f x = g y - f y
    rw [hconst x hx y hy,face_const hy hx]
  have h₁ := traverse (f := f) (g := g-f) (v := v) hc hn hf hs (by rwa [he]) 1
  rw [one_smul, add_sub_cancel] at h₁
  obtain ⟨x,hx,hx'⟩ := h₁
  exact ⟨x,hx.1,hx'.1⟩

end KiwiLean.R403.Zones
