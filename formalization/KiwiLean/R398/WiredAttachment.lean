import KiwiLean.R398.WiredAttachmentGeometry
import KiwiLean.R398.CriticalHarris

/-! RSW attachment conditional on ordinary local crossing and circuit
bounds at three fixed aspect ratios. Apart from those explicit bounds,
neither quasi-multiplicativity nor an arm exponent is needed. Harris is
applied to the literal site events, including the wired reach. -/

namespace KiwiLean.R398.Arm

open Set MeasureTheory
open KiwiLean.R404.Triangular
noncomputable section

private theorem openSites_mono_bits : Monotone openSites := by
  intro ω ν h x hx
  have hh := h x
  change ω x = true at hx
  change ν x = true
  rw [hx] at hh
  by_cases hn : ν x = true
  · exact hn
  · have hf := Bool.eq_false_of_not_eq_true hn
    rw [hf] at hh
    exact False.elim ((by decide : ¬ true ≤ false) hh)

theorem openCircuit_upper (r R : ℕ) : IsUpperSet (openCircuit r R) := by
  rintro ω ν h ⟨C,hC,hb⟩
  exact ⟨C,hC,fun x hx => let hc := hb x hx; ⟨hc.1,hc.2.1,openSites_mono_bits h hc.2.2⟩⟩

theorem openCircuit_local (r R : ℕ) : SiteLocal (boxAround 0 R) (openCircuit r R) := by
  intro ω ν same
  have transfer {α β : Config} (h : ∀ x ∈ boxAround 0 R, α x = β x) :
      α ∈ openCircuit r R → β ∈ openCircuit r R := by
    rintro ⟨C,hC,hb⟩
    refine ⟨C,hC,fun x hx => ?_⟩
    obtain ⟨hl,hu,ho⟩ := hb x hx
    exact ⟨hl,hu,(h x hu).symm.trans ho⟩
  exact ⟨transfer same,transfer (fun x hx => (same x hx).symm)⟩

theorem stripCross_upper (n : ℕ) : IsUpperSet (stripCross n) := by
  rintro ω ν h ⟨x,y,hx,hy,w⟩
  exact ⟨x,y,hx,hy,w.mono (inter_subset_inter_left _ (openSites_mono_bits h))⟩

theorem stripCross_local (n : ℕ) : SiteLocal (strip n) (stripCross n) := by
  intro ω ν same
  have he : openSites ω ∩ strip n = openSites ν ∩ strip n := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  change (∃ x y : Site, x.1 = 0 ∧ y.1 = (803*n:ℕ) ∧ Walk (openSites ω ∩ strip n) x y) ↔ _
  rw [he]
  rfl

theorem reach_upper (U : Set Site) (L : ℝ) : IsUpperSet (reach U L) := by
  rintro ω ν h ⟨x,⟨y,hy,w⟩,hx⟩
  exact ⟨x,⟨y,hy,w.mono (union_subset_union_left _ (openSites_mono_bits h))⟩,hx⟩

theorem innerDiskArm_upper (ℓ : ℝ) : IsUpperSet (innerDiskArm ℓ) := by
  rintro ω ν h ⟨x,hx,hr⟩
  exact ⟨x,mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp hx).mono
    (openSites_mono_bits h)),hr⟩

theorem innerDiskArm_local {ℓ : ℝ} (lp : 1 ≤ ℓ) :
    SiteLocal {x | euclideanRadius x < 50*ℓ+1} (innerDiskArm ℓ) := by
  intro ω ν same
  exact euclideanArm_agrees_on_finite_disk (by linarith : 0 < 50*ℓ) same

/-- Only conventional RSW bounds: two open annular circuits and one
left-to-right open rectangle crossing. Their events do not mention
a conditioned law or any one-arm probability. The aspect ratios
are fixed as n grows. -/
structure AttachmentRSW (p : ℝ) : Prop where
  pos : 0 < p
  inner : ∀ n : ℕ, 1 ≤ n →
    p ≤ (siteLaw critical).real (openCircuit (9*n) (20*n))
  outer : ∀ n : ℕ, 1 ≤ n →
    p ≤ (siteLaw critical).real (openCircuit (400*n) (802*n))
  across : ∀ n : ℕ, 1 ≤ n →
    p ≤ (siteLaw critical).real (stripCross n)

/-- Uniform lower bound on the literal conditional site arm. The
wired event is at radius 100ℓ, and the untouched reference arm at
radius 50ℓ, just as in the coupled error comparison. -/
theorem AttachmentRSW.attach {p : ℝ} (hRSW : AttachmentRSW p)
    {U : Set Site} (dom : Domain U) {ℓ : ℝ} (lp : 1 ≤ ℓ) (hu : disk (1604*ℓ) ⊆ U) :
    diskProb (50*ℓ) ≤ (1/p^3)*condArm U ℓ := by
  let n := ⌊ℓ⌋₊
  let μ := siteLaw critical
  let A := reach U (100*ℓ)
  let B := innerDiskArm ℓ
  let I := openCircuit (9*n) (20*n)
  let O := openCircuit (400*n) (802*n)
  let X := stripCross n
  let LA := outsideLayer U (100*ℓ)
  let LB := {x : Site | euclideanRadius x < 50*ℓ+1}
  let LI := boxAround 0 (20*n)
  let LO := boxAround 0 (802*n)
  let LX := strip n
  have hn : 1 ≤ n := by apply Nat.le_floor; simpa using lp
  have hI : p ≤ μ.real I := hRSW.inner n hn
  have hO : p ≤ μ.real O := hRSW.outer n hn
  have hX : p ≤ μ.real X := hRSW.across n hn
  have eA : SiteLocal LA A := by intro _ _ he; exact reach_local he
  have eB : SiteLocal LB B := innerDiskArm_local lp
  have eI : SiteLocal LI I := openCircuit_local _ _
  have eO : SiteLocal LO O := openCircuit_local _ _
  have eX : SiteLocal LX X := stripCross_local _
  have fA : LA.Finite := dom.1.subset fun _ hs => hs.1
  have fB : LB.Finite := finite_euclideanDisk _
  have fI : LI.Finite := finite_boxAround _ _
  have fO : LO.Finite := finite_boxAround _ _
  have fX : LX.Finite := (finite_boxAround 0 (803*n)).subset (strip_subset_box n)
  have uA : IsUpperSet A := reach_upper _ _
  have uB : IsUpperSet B := innerDiskArm_upper _
  have uI : IsUpperSet I := openCircuit_upper _ _
  have uO : IsUpperSet O := openCircuit_upper _ _
  have uX : IsUpperSet X := stripCross_upper _
  have pOX : p*p ≤ μ.real (O∩X) :=
    (mul_le_mul hO hX hRSW.pos.le measureReal_nonneg).trans
      (critical_harris fO fX uO uX eO eX)
  have pIOX : p^3 ≤ μ.real (I∩(O∩X)) := by
    rw [show p^3 = p*(p*p) by ring]
    exact (mul_le_mul hI pOX (mul_nonneg hRSW.pos.le hRSW.pos.le) measureReal_nonneg).trans
      (critical_harris fI (fO.union fX) uI (uO.inter uX) eI (eO.inter eX))
  have pBIOX : μ.real B * p^3 ≤ μ.real (B∩(I∩(O∩X))) :=
    (mul_le_mul_of_nonneg_left pIOX measureReal_nonneg).trans
      (critical_harris fB (fI.union (fO.union fX)) uB (uI.inter (uO.inter uX))
        eB (eI.inter (eO.inter eX)))
  have pFinal : μ.real A * (μ.real B * p^3) ≤ armProb U :=
    ((mul_le_mul_of_nonneg_left pBIOX measureReal_nonneg).trans
      (critical_harris fA (fB.union (fI.union (fO.union fX))) uA
        (uB.inter (uI.inter (uO.inter uX))) eA (eB.inter (eI.inter (eO.inter eX))))).trans
      (measureReal_mono (attachment_subset lp hu))
  have hr := reachProb_pos dom lp
  rw [condArm,div_mul_div_comm,one_mul]
  apply (le_div_iff₀ (mul_pos (pow_pos hRSW.pos _) hr)).2
  change μ.real B * (p^3 * μ.real A) ≤ armProb U
  convert pFinal using 1; ring

theorem AttachmentRSW.attach_uniform {p : ℝ} (hRSW : AttachmentRSW p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U : Set Site} {ℓ : ℝ}, Domain U → 1 ≤ ℓ →
      disk (1604*ℓ) ⊆ U → diskProb (50*ℓ) ≤ K * condArm U ℓ :=
  ⟨1/p^3,by have := hRSW.pos; positivity,fun dom lp hu => hRSW.attach dom lp hu⟩

end
end KiwiLean.R398.Arm
