import KiwiLean.R404.Dec24PhysicalDiskCircles
/-! Nolin's (5.5)/(7.13) single-site rhombus four-arm upper envelope,
without treating the axial rhombus as the GPS coordinate square. Nolin
relaxes the color at the outer endpoint. Keep its *last colored neighbor*,
not the uncolored endpoint. DGLZ's Euclidean asymptotic bounds this
envelope uniformly over positive integer radii, after finite scales. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped Topology
def axialRim (n:ℕ) : Set Site := {s|∃ v:Site,adjacent s v ∧ siteRadius v=n}
/-- The four arms are vertex-disjoint, alternating in cyclical order,
through strictly interior colored sites up to their final edge. Dropping
restrictions on the four outer markers only enlarges Nolin's event. -/
def fourEnvelope (n:ℕ) : Set Config := {ω|∃ A:Threads ω (axialRim n),
   ∀ i,∃ v x:Site,siteRadius v=n ∧ adjacent x v ∧
      Walk (A.region i∩{y:Site|siteRadius y<n}) (neighbor (A.direction i)) x}
def axialFour (n:ℕ) : ℝ := (siteLaw KiwiLean.R398.Arm.critical).real (fourEnvelope n)

theorem axial_in_disk {n:ℕ} (big:4≤n) : axialRim n ⊆ diskExit ((1/4:ℝ)*n) := by
  rintro s ⟨v,e,hv⟩
  have H:=latticeRadius_le_twice_euclidean v
  rw [hv] at H
  have G:=adjacent_euclideanRadius_le e
  have n4:(4:ℝ)≤n:=by exact_mod_cast big
  change _ ≤ euclideanRadius s
  linarith only [H,G,n4]
theorem envelope_disk {n:ℕ}(big:4≤n) : axialFour n ≤ Clock.weight (diskExit ((1/4:ℝ)*n)) := by
  apply measureReal_mono
  rintro ω ⟨A,_⟩
  exact alternating_mono (axial_in_disk big) ⟨A⟩
  exact measure_ne_top _ _
theorem axial_upper {c:ℝ} (H:Sharp (fun R=>Clock.weight (diskExit R)) c) :
    ∃ C:ℝ,0<C ∧ ∀ n:ℕ,axialFour n*(n:ℝ)^(5/4:ℝ)≤C := by
  have h:=H.dilate (b:=(1/4:ℝ)) (by norm_num)
  let c' := c/(1/4:ℝ)^(5/4:ℝ)
  have lim : Tendsto (fun n:ℕ=>Clock.weight (diskExit ((1/4:ℝ)*(n:ℝ)))*(n:ℝ)^(5/4:ℝ)) atTop (𝓝 c') :=
    h.comp tendsto_natCast_atTop_atTop
  obtain ⟨M,tail⟩:=eventually_atTop.mp (lim.eventually_lt_const (show c'<c'+1 by linarith))
  let N:=max 4 M
  refine ⟨max 1 (max (c'+1) ((N:ℝ)^(5/4:ℝ))),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro n
  by_cases large:N≤n
  · have m:M≤n:=(le_max_right _ _).trans large
    have n4:4≤n:=(le_max_left _ _).trans large
    exact (mul_le_mul_of_nonneg_right (envelope_disk n4) (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
      ((tail n m).le.trans ((le_max_left _ _).trans (le_max_right _ _)))
  · have nN:(n:ℝ)≤N:=Nat.cast_le.mpr (le_of_not_ge large)
    have one : axialFour n≤1 := measureReal_le_one
    have cap:=mul_le_mul_of_nonneg_right one (Real.rpow_nonneg (Nat.cast_nonneg n) (5/4:ℝ))
    rw [one_mul] at cap
    exact cap.trans ((Real.rpow_le_rpow (Nat.cast_nonneg n) nN (by norm_num)).trans ((le_max_right _ _).trans (le_max_right _ _)))
#print axioms envelope_disk
#print axioms axial_upper
end KiwiLean.R404.Triangular.OrdinaryArms
