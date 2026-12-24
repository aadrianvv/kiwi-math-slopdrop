import KiwiLean.P6b.TwoPartProjection
import KiwiLean.P6b.JointTypical

/-! P6b §4: simultaneous endpoint geometry. Each selected endpoint only
needs a linear-sized set of neighbors in the opposite color of the
base. The neighbor sets need not intersect and may overlap arbitrarily. -/
namespace KiwiLean.P6b.TwoPart
open KiwiLean.P6a Finset Filter Topology
open scoped Classical
noncomputable section

variable {W V A I J : Type}

def rare [Fintype I] (v : J → ℝ) (k : I → J) (R : I → Finset W) (ε : ℝ) (x : W → ℝ) :
    Prop := ∃ i ∈ (univ : Finset I), Box.Few (R i) (v (k i)-ε) 0 x

section Links
variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]

theorem endpoint_bound (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V)
    (F : SimpleGraph (A ⊕ I)) [DecidableRel F.Adj]
    {b ε : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) {h : ℕ} (hh : h ≤ F.edgeFinset.card)
    (hA : ∀ u v, ¬ F.Adj (.inl u) (.inl v)) (hI : ∀ i j, ¬ F.Adj (.inr i) (.inr j))
    (hedge : ∀ u i, F.Adj (.inl u) (.inr i) →
      G.Adj (returned e (.inl u)) (returned e (.inr i)))
    (v : J → ℝ) (k : I → J) (R : I → Finset W)
    (hlink : ∀ i, ∀ w ∈ R i, G.Adj (returned e (.inr i)) (baseMap e w))
    (hsmall : ∀ i, b ≤ 1-v (k i)+ε) :
    gridVolume G ≤ Box.restrictedVolume (G.comap (baseMap e)) (rare v k R ε) +
      gridVolume (G.comap (baseMap e)) * (U b h * ∏ i, (1-v (k i)+ε)) := by
  let c : A ⊕ I → ℝ := Sum.elim (fun _ ↦ 1) (fun i ↦ 1-v (k i)+ε)
  have hc : ∏ t, c t = ∏ i, (1-v (k i)+ε) := by
    rw [Fintype.prod_sum_type]
    simp [c]
  rw [← hc]
  apply mixed_fiber G e F hb hb' hh hA hI hedge c (fun _ ↦ rfl) hsmall
    (rare v k R ε) (Box.joint_down univ R (fun i ↦ v (k i)-ε) 0)
  intro x hx _ hx'
  rintro (u|i)
  · simpa only [sum_singleton,c,Sum.elim_inl] using
      hx {returned e (.inl u)} (by simp)
  · have hn : ¬ Box.Few (R i) (v (k i)-ε) 0 (x ∘ baseMap e) :=
      fun h ↦ hx' ⟨i,mem_univ _,h⟩
    unfold Box.Few at hn
    obtain ⟨w,hw⟩ := card_pos.mp (lt_of_not_ge hn)
    obtain ⟨hw,hhi⟩ := mem_filter.mp hw
    have ha := hlink i w hw
    have hcl : G.IsClique (({returned e (.inr i),baseMap e w} : Finset V) : Set V) := by
      simpa using (fun _ : returned e (.inr i) ≠ baseMap e w ↦ ha)
    have hne : returned e (.inr i) ∉ ({baseMap e w} : Finset V) := by simpa using ha.ne
    have hp := hx _ hcl
    rw [sum_insert hne,sum_singleton] at hp
    change v (k i)-ε ≤ x (baseMap e w) at hhi
    change x (returned e (.inr i)) ≤ 1-v (k i)+ε
    linarith only [hp,hhi]

end Links

/-- Uniform in the number of isolates, the placement of the selected
edges, and all endpoint neighborhoods. For bounded endpoint count, the
relative error tends to zero as ξ does. All regularity assumptions are
on the base induced by deleting the isolates and the selected endpoints. -/
theorem linked_geometry [Fintype J] [DecidableEq J] [Nonempty J]
    {v : J → ℝ} (hv : ∀ r, 0 < v r) (hs : ∑ r, v r = 1)
    {ε η ξ : ℝ} (hε : 0 < ε) (hη : 0 < η) (hξ : 0 < ξ) :
    ∃ δ > 0, ∃ N : ℕ,
    ∀ (V W A I : Type) [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] [Nonempty W]
      [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
      (G : SimpleGraph V) (e : W ⊕ (A ⊕ I) ≃ V)
      (F : SimpleGraph (A ⊕ I)) [DecidableRel F.Adj]
      (c : W → J) (k : I → J) (R : I → Finset W) (b : ℝ) (h : ℕ),
      let B := G.comap (baseMap e)
      N ≤ Fintype.card W →
      (∀ r, |partMass c r - v r| ≤ δ) →
      (mismatch B.Adj (fun x y ↦ c x ≠ c y):ℝ) ≤ δ^2 * (Fintype.card W:ℝ)^2 →
      Real.exp ((Fintype.card W:ℝ)*((∑ r, v r * Real.log (v r))-δ)) ≤ gridVolume B →
      (∀ i, ∀ w ∈ R i, c w = k i) →
      (∀ i, η * Fintype.card W ≤ ((R i).card:ℝ)) →
      (∀ i, ∀ w ∈ R i, G.Adj (returned e (.inr i)) (baseMap e w)) →
      (∀ u z, ¬ F.Adj (.inl u) (.inl z)) → (∀ i j, ¬ F.Adj (.inr i) (.inr j)) →
      (∀ u i, F.Adj (.inl u) (.inr i) → G.Adj (returned e (.inl u)) (returned e (.inr i))) →
      0 ≤ b → b ≤ 1 → (∀ i, b ≤ 1-v (k i)+ε) → h ≤ F.edgeFinset.card →
      gridVolume G ≤ gridVolume B * ((Fintype.card I:ℝ)*ξ +
        U b h * ∏ i, (1-v (k i)+ε)) := by
  obtain ⟨μ,hμ,δ,hδ,N,hN⟩ := Box.typical_relative hv hs hε hη hξ
  refine ⟨δ,hδ,N,?_⟩
  intro V W A I _ _ _ _ _ _ _ _ _ G e F _ c k R b h B hn hm hedit hr hcol hsz
    hlink hA hI hedge hb hb' hsmall hh
  obtain ⟨_,hbad⟩ := hN W B c hn hm hedit hr
  have hsingle (i : I) : Box.restrictedVolume B (Box.Few (R i) (v (k i)-ε) 0) ≤
      ξ * gridVolume B := by
    have H := hbad {k i} (fun _ ↦ R i) 0
      (fun r hr w hw ↦ (hcol i w hw).trans (mem_singleton.mp hr).symm)
      (fun _ _ ↦ hsz i) (by rw [Nat.cast_zero]; positivity)
    simpa using H
  have hsum : Box.restrictedVolume B (rare v k R ε) ≤
      (Fintype.card I:ℝ)*(ξ * gridVolume B) := by
    refine (Box.joint_low B univ R (fun i ↦ v (k i)-ε) 0).trans ?_
    have H := sum_le_sum (s := univ) (fun i _ ↦ hsingle i)
    simpa only [sum_const,card_univ,nsmul_eq_mul] using H
  refine (endpoint_bound G e F hb hb' hh hA hI hedge v k R hlink hsmall).trans
    ((add_le_add hsum le_rfl).trans_eq ?_)
  dsimp only [B]
  ring

#print axioms endpoint_bound
#print axioms linked_geometry
end
end KiwiLean.P6b.TwoPart
