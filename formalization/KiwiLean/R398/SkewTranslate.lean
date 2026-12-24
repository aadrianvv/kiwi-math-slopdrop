import KiwiLean.R398.SkewMirrorPaste
import KiwiLean.R398.Dec23RectangleCylinders
import KiwiLean.R398.Dec23CriticalColorReversal

/-! Exact horizontal translation of the skew crossing and the
two mirror hooks. This allows normalized slab geometry to be
used at the left half's original coordinates. -/

namespace KiwiLean.R404.Triangular

open Set
open scoped ENNReal Classical
noncomputable section

private theorem shift_skewSite {l r lo hi : ℤ} (d : ℤ) {z : Site} (h : z ∈ skewSites l r lo hi) :
    (d,0)+z ∈ skewSites (d+l) (d+r) (d+lo) (d+hi) := by
  have H := h.2.2
  change lo ≤ z.1+2*z.2 ∧ z.1+2*z.2 ≤ hi at H
  have hx := h.1
  have hx' := h.2.1
  change (d+l ≤ d+z.1) ∧ (d+z.1 ≤ d+r) ∧ (d+lo ≤ d+z.1+2*(0+z.2)) ∧ (d+z.1+2*(0+z.2) ≤ d+hi)
  omega

private theorem shift_skewWalk {l r lo hi : ℤ} (d : ℤ) {x y : Site} {ω : Config}
    (p : Walk (openSites (shiftConfig (d,0) ω) ∩ skewSites l r lo hi) x y) :
    Walk (openSites ω ∩ skewSites (d+l) (d+r) (d+lo) (d+hi)) ((d,0)+x) ((d,0)+y) :=
  p.add_left (d,0) (fun _ hz => ⟨hz.1,shift_skewSite d hz.2⟩)

theorem shift_skewAcross (d : ℤ) {l r lo hi : ℤ} {ω : Config}
    (p : shiftConfig (d,0) ω ∈ skewAcross l r lo hi) :
    ω ∈ skewAcross (d+l) (d+r) (d+lo) (d+hi) := by
  obtain ⟨x,y,hx,hy,w⟩ := p
  exact ⟨(d,0)+x,(d,0)+y,by change d+x.1=d+l; rw [hx],by change d+y.1=d+r; rw [hy],
    shift_skewWalk d w⟩

theorem shift_rightHook (d : ℤ) {l a r lo hi : ℤ} {ω : Config}
    (p : shiftConfig (d,0) ω ∈ rightHook l a r lo hi) :
    ω ∈ rightHook (d+l) (d+a) (d+r) (d+lo) (d+hi) := by
  obtain ⟨x,y,hx,w,hy⟩ := p
  refine ⟨(d,0)+x,(d,0)+y,by change d+x.1=d+l; rw [hx],shift_skewWalk d w,?_⟩
  rcases hy with he|⟨z,hz,hz₁,hz₂,hq⟩
  · exact Or.inl (by change d+y.1=d+r; rw [he])
  · refine Or.inr ⟨(d,0)+z,shift_skewSite d hz,by change d+a ≤ d+z.1; omega,?_,?_⟩
    · change d+hi-1 ≤ d+z.1+2*(0+z.2)
      dsimp only [skewHeight] at hz₂
      omega
    · rcases hq with he|⟨hl,ha⟩
      · exact Or.inl (congrArg (fun z : Site => (d,0)+z) he)
      · exact Or.inr ⟨by change d+a<d+z.1; omega,(adjacent_add_left_iff (d,0) y z).mpr ha⟩

theorem shift_leftHook (d : ℤ) {l a r lo hi : ℤ} {ω : Config}
    (p : shiftConfig (d,0) ω ∈ leftHook l a r lo hi) :
    ω ∈ leftHook (d+l) (d+a) (d+r) (d+lo) (d+hi) := by
  obtain ⟨x,y,hx,w,hy⟩ := p
  refine ⟨(d,0)+x,(d,0)+y,by change d+x.1=d+r; rw [hx],shift_skewWalk d w,?_⟩
  rcases hy with he|⟨z,hz,hz₁,hz₂,hq⟩
  · exact Or.inl (by change d+y.1=d+l; rw [he])
  · refine Or.inr ⟨(d,0)+z,shift_skewSite d hz,by change d+z.1≤d+a; omega,?_,?_⟩
    · change d+hi-1 ≤ d+z.1+2*(0+z.2)
      dsimp only [skewHeight] at hz₂
      omega
    · rcases hq with he|⟨hl,ha⟩
      · exact Or.inl (congrArg (fun z : Site => (d,0)+z) he)
      · exact Or.inr ⟨by change d+z.1<d+a; omega,(adjacent_add_left_iff (d,0) y z).mpr ha⟩

theorem skew_hooks_glue_original {s : ℕ} (hs : 0 < s) {lo hi : ℤ}
    (height : ∀ z ∈ skewSites (s:ℤ) (3*(s:ℤ)) lo hi, -(6*(s:ℤ)) ≤ z.2 ∧ z.2 < 6*(s:ℤ)) :
    rightHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi ∩
      leftHook (s:ℤ) (2*(s:ℤ)) (3*(s:ℤ)) lo hi ⊆ skewAcross (s:ℤ) (3*(s:ℤ)) lo hi := by
  intro ω h
  let ω' := shiftConfig (-(s:ℤ),0) ω
  have e : shiftConfig ((s:ℤ),0) ω' = ω := by
    funext z
    change ω ((-(s:ℤ),0)+(((s:ℤ),0)+z)) = ω z
    rw [← add_assoc, show ((-(s:ℤ),0) : Site)+((s:ℤ),0)=0 by ext <;> simp,zero_add]
  let w := 2*s
  have hL : (s:ℤ)+(s:ℤ) = (w:ℤ) := by dsimp [w]; omega
  have hR : (s:ℤ)+3*(s:ℤ) = 2*(w:ℤ) := by dsimp [w]; omega
  have p := shift_rightHook (s:ℤ) (ω := ω') (e.symm ▸ h.1)
  have q := shift_leftHook (s:ℤ) (ω := ω') (e.symm ▸ h.2)
  rw [hL,hR] at p q
  have ht (z : Site) (hz : z ∈ skewSites (w:ℤ) (2*(w:ℤ)) ((s:ℤ)+lo) ((s:ℤ)+hi)) :
      -(3*(w:ℤ)) ≤ z.2 ∧ z.2 < 3*(w:ℤ) := by
    have H := shift_skewSite (-(s:ℤ)) hz
    have t : ((-(s:ℤ),0):Site)+z ∈ skewSites (s:ℤ) (3*(s:ℤ)) lo hi := by
      convert H using 2 <;> (try dsimp only [w]) <;> omega
    have y := height _ t
    change -(6*(s:ℤ)) ≤ 0+z.2 ∧ 0+z.2 < 6*(s:ℤ) at y
    simp only [zero_add] at y
    dsimp [w]
    omega
  have bound : ω' ∈ skewAcross (w:ℤ) (2*(w:ℤ)) ((s:ℤ)+lo) ((s:ℤ)+hi) :=
    skew_hooks_glue (by omega : 0 < w) ht ⟨p,q⟩
  have good := shift_skewAcross (-(s:ℤ)) bound
  rwa [show -(s:ℤ)+(w:ℤ)=(s:ℤ) by dsimp [w]; omega,
    show -(s:ℤ)+2*(w:ℤ)=3*(s:ℤ) by dsimp [w]; omega,neg_add_cancel_left,neg_add_cancel_left] at good

#print axioms skew_hooks_glue_original

end
end KiwiLean.R404.Triangular

