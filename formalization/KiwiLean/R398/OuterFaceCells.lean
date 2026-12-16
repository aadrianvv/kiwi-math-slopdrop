import KiwiLean.R398.OuterFaceDarts

/-! The two literal triangular cells of each unit square form a
locally finite closed cover. At any encounter point all incident
cells are connected by dual steps across primal edges through that
point. This turns the finite signed ray count into a locally
constant function on the complement of the actual polygonal trace. -/

namespace KiwiLean.R404.Triangular

open Set Relation Metric Filter
open scoped Classical
noncomputable section

namespace PlaneCell

def origin : PlaneCell → Site
  | lower a b => (a,b)
  | upper a b => (a,b)

def region : PlaneCell → Set Plane
  | lower a b => {z | (a:ℝ) ≤ z.1 ∧ (b:ℝ) ≤ z.2 ∧ z.1+z.2 ≤ (a:ℝ)+b+1}
  | upper a b => {z | z.1 ≤ (a:ℝ)+1 ∧ z.2 ≤ (b:ℝ)+1 ∧ (a:ℝ)+b+1 ≤ z.1+z.2}

theorem mem_region_bounds {C : PlaneCell} {z : Plane} (hz : z ∈ region C) :
    (origin C).1 ≤ z.1 ∧ z.1 ≤ (origin C).1+1 ∧
      (origin C).2 ≤ z.2 ∧ z.2 ≤ (origin C).2+1 := by
  cases C with
  | lower a b =>
    obtain ⟨h₁,h₂,h₃⟩ := hz
    change (a:ℝ) ≤ z.1 ∧ z.1 ≤ (a:ℝ)+1 ∧ (b:ℝ) ≤ z.2 ∧ z.2 ≤ (b:ℝ)+1
    exact ⟨h₁,by linarith,h₂,by linarith⟩
  | upper a b =>
    obtain ⟨h₁,h₂,h₃⟩ := hz
    change (a:ℝ) ≤ z.1 ∧ z.1 ≤ (a:ℝ)+1 ∧ (b:ℝ) ≤ z.2 ∧ z.2 ≤ (b:ℝ)+1
    exact ⟨by linarith,h₁,by linarith,h₂⟩

theorem isClosed_region (C : PlaneCell) : IsClosed (region C) := by
  cases C with
  | lower a b =>
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  | upper a b =>
    exact (isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_snd continuous_const).inter
        (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

theorem exists_region (z : Plane) : ∃ C : PlaneCell, z ∈ region C := by
  let a := ⌊z.1⌋
  let b := ⌊z.2⌋
  have ha : (a:ℝ) ≤ z.1 := Int.floor_le _
  have hb : (b:ℝ) ≤ z.2 := Int.floor_le _
  have ha' : z.1 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hb' : z.2 < (b:ℝ)+1 := Int.lt_floor_add_one _
  rcases le_or_gt (z.1+z.2) ((a:ℝ)+b+1) with h|h
  · exact ⟨lower a b,ha,hb,h⟩
  · exact ⟨upper a b,ha'.le,hb'.le,h.le⟩

/-- Only cells containing z can meet all sufficiently small
neighborhoods of z. The proof uses a finite list of integer
coordinates near z and closedness of their actual triangles. -/
theorem eventually_incident (z : Plane) :
    ∀ᶠ w in nhds z, ∀ C : PlaneCell, w ∈ region C → z ∈ region C := by
  let a := ⌊z.1⌋
  let b := ⌊z.2⌋
  let S : Finset Site := Finset.Icc (a-2) (a+2) ×ˢ Finset.Icc (b-2) (b+2)
  let code : PlaneCell → Bool × Site := fun C => (match C with | lower _ _ => false | upper _ _ => true,
      origin C)
  have inj : Function.Injective code := by
    intro C D h
    cases C <;> cases D <;> simp [code,origin] at h ⊢ <;> exact h
  let W : Finset (Bool×Site) := (Finset.univ : Finset Bool) ×ˢ S
  let T : Set PlaneCell := code ⁻¹' (W : Set (Bool×Site))
  have finT : T.Finite := W.finite_toSet.preimage inj.injOn
  have hδ : ∀ᶠ w in nhds z, |w.1-z.1| < (1:ℝ) ∧ |w.2-z.2| < 1 := by
    have h₁ : ∀ᶠ w : Plane in nhds z, w.1 ∈ Metric.ball z.1 (1:ℝ) :=
      continuous_fst.continuousAt (ball_mem_nhds z.1 (by norm_num))
    have h₂ : ∀ᶠ w : Plane in nhds z, w.2 ∈ Metric.ball z.2 (1:ℝ) :=
      continuous_snd.continuousAt (ball_mem_nhds z.2 (by norm_num))
    filter_upwards [h₁,h₂] with w hs ht using ⟨by simpa [Real.dist_eq] using hs,by simpa [Real.dist_eq] using ht⟩
  have hnear : ∀ᶠ w : Plane in nhds z, ∀ C ∈ T, z ∉ region C → w ∉ region C := by
    rw [finT.eventually_all]
    intro C _
    by_cases hz : z ∈ region C
    · exact Filter.Eventually.of_forall (fun _ hn => (hn hz).elim)
    · exact Filter.Eventually.mono ((isClosed_region C).isOpen_compl.mem_nhds hz) (fun _ h _ => h)
  filter_upwards [hδ,hnear] with w hw hn
  intro C hC
  by_contra hz
  have hB := mem_region_bounds hC
  have ha : (a:ℝ) ≤ z.1 := Int.floor_le _
  have hb : (b:ℝ) ≤ z.2 := Int.floor_le _
  have ha' : z.1 < (a:ℝ)+1 := Int.lt_floor_add_one _
  have hb' : z.2 < (b:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨h₁,h₁'⟩ := abs_lt.mp hw.1
  obtain ⟨h₂,h₂'⟩ := abs_lt.mp hw.2
  have h₀ : C ∈ T := by
    change code C ∈ (Finset.univ : Finset Bool) ×ˢ S
    simp only [Finset.mem_product,Finset.mem_univ,true_and]
    change origin C ∈ S
    simp only [S,Finset.mem_product,Finset.mem_Icc]
    exact ⟨⟨by exact_mod_cast (show (a:ℝ)-2 ≤ ((origin C).1:ℝ) by linarith),
      by exact_mod_cast (show ((origin C).1:ℝ) ≤ (a:ℝ)+2 by linarith)⟩,
      ⟨by exact_mod_cast (show (b:ℝ)-2 ≤ ((origin C).2:ℝ) by linarith),
        by exact_mod_cast (show ((origin C).2:ℝ) ≤ (b:ℝ)+2 by linarith)⟩⟩
  exact hn C h₀ hz hC

private theorem floor_grid_x {a : ℤ} {x : ℝ} (ha : (a:ℝ) ≤ x) (hb : x < (a:ℝ)+1)
    {i : ℤ} (h₁ : (i:ℝ) ≤ x) (h₂ : x ≤ (i:ℝ)+1) : i = a ∨ i = a-1 := by
  have hi : i ≤ a := by
    by_contra! h
    have h' : (a:ℝ)+1 ≤ i := by exact_mod_cast (show a+1 ≤ i by omega)
    linarith
  have hj : a ≤ i+1 := by exact_mod_cast (show (a:ℝ) ≤ i+1 by linarith)
  omega

/-- Closed-cell incidence has exactly five local types: generic
interior, diagonal, horizontal, vertical, and lattice vertex. -/
theorem incident_cases {C : PlaneCell} {z : Plane} (hz : z ∈ region C) {a b : ℤ}
    (ha : (a:ℝ) ≤ z.1) (ha' : z.1 < (a:ℝ)+1) (hb : (b:ℝ) ≤ z.2) (hb' : z.2 < (b:ℝ)+1) :
    (C = lower a b ∧ z.1+z.2 ≤ (a:ℝ)+b+1) ∨
    (C = upper a b ∧ (a:ℝ)+b+1 ≤ z.1+z.2) ∨
    (C = upper (a-1) b ∧ z.1 = a) ∨
    (C = upper a (b-1) ∧ z.2 = b) ∨
    (C = lower (a-1) b ∧ z = sitePoint (a,b)) ∨
    (C = lower a (b-1) ∧ z = sitePoint (a,b)) ∨
    (C = upper (a-1) (b-1) ∧ z = sitePoint (a,b)) := by
  have hB := mem_region_bounds hz
  have hhX := floor_grid_x ha ha' hB.1 hB.2.1
  have hhY := floor_grid_x hb hb' hB.2.2.1 hB.2.2.2
  cases C with
  | lower i j =>
    change i=a ∨ i=a-1 at hhX
    change j=b ∨ j=b-1 at hhY
    obtain ⟨h₁,h₂,h₃⟩ := hz
    rcases hhX with rfl|rfl <;> rcases hhY with rfl|rfl
    · exact Or.inl ⟨rfl,h₃⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        Prod.ext (by simp [sitePoint]; push_cast at h₃; linarith)
          (by simp [sitePoint]; push_cast at h₃; linarith)⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,
        Prod.ext (by simp [sitePoint]; push_cast at h₃; linarith)
          (by simp [sitePoint]; push_cast at h₃; linarith)⟩))))
    · exfalso
      push_cast at h₃
      linarith
  | upper i j =>
    change i=a ∨ i=a-1 at hhX
    change j=b ∨ j=b-1 at hhY
    obtain ⟨h₁,h₂,h₃⟩ := hz
    rcases hhX with rfl|rfl <;> rcases hhY with rfl|rfl
    · exact Or.inr (Or.inl ⟨rfl,h₃⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,by push_cast at h₂; linarith⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,by push_cast at h₁; linarith⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
        Prod.ext (by simp [sitePoint]; push_cast at h₁; linarith)
          (by simp [sitePoint]; push_cast at h₂; linarith)⟩)))))

end PlaneCell

end
end KiwiLean.R404.Triangular
