import KiwiLean.R404.RingRoughNetCollar

/-! Three unpainted positive path events read both colours of the
painted physical net. Direct contacts with the paint are deterministic
bits of the fixed finite cover. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def netSignal (n i : ℕ) (T : Fin 3 → Set ℂ) (j : Option Bool) (N : ℝ) : Set Config :=
  let S := physicalPanel (netWidth n) N T
  let C := boxAround 0 ⌊panelStep i * N⌋₊
  {ω | let W := (openSites ω ∩ S 0) \ C
       match j with
       | none => across W (S 1) (S 2)
       | some false => across W (S 1) (shore C)
       | some true => across W (S 2) (shore C)}

def directHit (n : ℕ) (T : Fin 3 → Set ℂ) (j : Fin 3) : Prop :=
  ∃ z ∈ T j, ‖z‖ < netWidth n

def netAnswer (n : ℕ) (T : Fin 3 → Set ℂ) (b : Bool) (bits : Option Bool → Bool) : Prop :=
  bits none ∨ (b ∧ directHit n T 0) ∧ (directHit n T 1 ∨ bits (some false)) ∧
    (directHit n T 2 ∨ bits (some true))

theorem net_read {n i : ℕ} (clear : cleanSquare n i)
    {T : Fin 3 → Set ℂ} (sub : ∀ j, T j ⊆ panelNet n)
    (b : Bool) {N : ℝ} (np : 0 < N) (ω : Config) :
    ω ∈ physicalPath (panelStep i) (netWidth n) T b N ↔
      netAnswer n T b (fun j => decide (ω ∈ netSignal n i T j N)) := by
  let S := physicalPanel (netWidth n) N T
  let C := boxAround 0 ⌊panelStep i * N⌋₊
  let W := (openSites ω ∩ S 0) \ C
  have inside (j) {x : Site} (hx : x ∈ C) : x ∈ S j ↔ directHit n T j :=
    clean_square_membership clear sub np j hx
  have hit (j) : (S j ∩ C).Nonempty ↔ directHit n T j := by
    constructor
    · rintro ⟨x,hx,cx⟩; exact (inside j cx).mp hx
    have zero : (0:Site) ∈ C := by simp [C,boxAround,latticeDist_self]
    exact fun h => ⟨0,(inside j zero).mpr h,zero⟩
  change across (openSites (square ⌊panelStep i * N⌋₊ b ω) ∩ S 0) (S 1) (S 2) ↔ _
  simp only [netAnswer,decide_eq_true_eq]
  change _ ↔ across W (S 1) (S 2) ∨ (b ∧ directHit n T 0) ∧
    (directHit n T 1 ∨ across W (S 1) (shore C)) ∧ (directHit n T 2 ∨ across W (S 2) (shore C))
  by_cases on : b ∧ directHit n T 0
  · have eq : openSites (square ⌊panelStep i * N⌋₊ b ω) ∩ S 0 = W ∪ C := by
      ext x
      change ((if x ∈ C then b else ω x) = true ∧ x ∈ S 0) ↔
        ((ω x = true ∧ x ∈ S 0) ∧ x ∉ C) ∨ x ∈ C
      by_cases hx : x ∈ C
      · simp [hx,on.1,(inside 0 hx).mpr on.2]
      simp [hx]
    rw [eq,wired_with_contacts (C:=C) (fun _ hx _ hy => walk_boxAround hx hy)]
    simp only [reaches,hit,on,true_and]
  have eq : openSites (square ⌊panelStep i * N⌋₊ b ω) ∩ S 0 = W := by
    ext x
    change ((if x ∈ C then b else ω x) = true ∧ x ∈ S 0) ↔
      ((ω x = true ∧ x ∈ S 0) ∧ x ∉ C)
    by_cases hx : x ∈ C
    · simp [hx,inside 0 hx,on]
    simp [hx]
  simp only [eq,on,false_and,or_false]

theorem net_cauchy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {R : ℕ → ℝ} (rp : ∀ k, 0 < R k) {G : ℕ → Ω → Config} {n i : ℕ} (clear : cleanSquare n i)
    {T : Fin 3 → Set ℂ} (sub : ∀ j, T j ⊆ panelNet n) (b : Bool)
    (read : ∀ j, eventCauchy μ (fun k => G k ⁻¹' netSignal n i T j (R k))) :
    eventCauchy μ (fun k => G k ⁻¹' physicalPath (panelStep i) (netWidth n) T b (R k)) := by
  convert eventCauchy_formula μ _ read (netAnswer n T b) using 1
  funext k
  exact Set.ext fun ω => net_read clear sub b (rp k) (G k ω)

#print axioms net_read
#print axioms net_cauchy
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
