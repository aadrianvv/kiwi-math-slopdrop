import KiwiLean.R404.Dec24GPSWiredBoxShields

/-! No price is lost when the paths cross the shielding annuli. Failure
of every open shield is decreasing. An arbitrary increasing local event,
however rare, therefore pays the FULL geometric failure cost by the
opposite-monotonicity form of Harris. Supports may intersect. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal

theorem upper_noShield_complement (a m : ℕ) : IsUpperSet ((noShield a m)ᶜ) := by
  induction m with
  | zero=>simp only [noShield,compl_univ];exact isUpperSet_empty
  | succ m ih=>
    change IsUpperSet ((noShield a m ∩ (trialSuccess _)ᶜ)ᶜ)
    rw [Set.compl_inter,compl_compl]
    exact ih.union (trialSuccess_upper _)

theorem harris_noShield_price {c : ℝ} (rs : AnnularSearchRSW c) {a m : ℕ} (a0 : 20≤a)
    {A : Set Site} {E : Set Config} (fin : A.Finite) (loc : SiteLocal A E) (up : IsUpperSet E) :
    (siteLaw critical).real (E ∩ noShield a m) ≤ (siteLaw critical).real E * (1-c)^m := by
  let μ:=siteLaw critical
  let N:=noShield a m
  have fB : (shieldingSites a m).Finite := (finite_boxAround 0 _).subset sdiff_subset
  have lc : SiteLocal (shieldingSites a m) Nᶜ :=
    by intro w v eq;exact not_congr (noShield_local (by omega : 0<a) m (ω:=w) (ν:=v) eq)
  have mN : MeasurableSet N := (noShield_local (by omega : 0<a) m).measurableSet fB
  have prod := critical_harris fin fB up (upper_noShield_complement a m) loc lc
  have obs : E ∩ N = E \ (E∩Nᶜ) := by ext w; simp
  change μ.real (E∩N) ≤ μ.real E*(1-c)^m
  rw [obs,measureReal_sdiff inter_subset_left ((loc.measurableSet fin).inter mN.compl)]
  change μ.real E * μ.real Nᶜ ≤ μ.real (E∩Nᶜ) at prod
  rw [measureReal_compl mN,probReal_univ] at prod
  have cmp:=mul_le_mul_of_nonneg_left (noShield_price rs a0 m) (show 0≤μ.real E from measureReal_nonneg)
  change μ.real E * μ.real N ≤ _ at cmp
  linarith only [prod,cmp,show μ.real E*(1-μ.real N)=μ.real E-μ.real E*μ.real N by ring]

theorem open_sites_mono_for_shield : Monotone openSites := by
  intro w v h x hx
  have t:=h x
  change w x=true at hx
  rw [hx] at t
  change v x=true
  by_contra hn
  rw [Bool.eq_false_of_not_eq_true hn] at t
  exact (by decide : ¬ true ≤ false) t

theorem wiredMeets_increasing (U T : Set Site) : IsUpperSet (wiredMeets U T) := by
  rintro ω ν le ⟨z,hz,y,ny,p⟩
  exact ⟨z,hz,y,ny,p.mono (union_subset_union_left _ (open_sites_mono_for_shield le))⟩

theorem wiredMeets_local (U T : Set Site) : SiteLocal U (wiredMeets U T) := by
  intro w v eq
  change (∃z∈T,z∈wired U w) ↔ _
  rw [wired_local eq]
  rfl

/-- Shielding a distant whole box or a distant site, relative to the
true joint event, not to an independent replacement. -/
theorem whole_joint_remote_error {c : ℝ} (rs : AnnularSearchRSW c) {U T : Set Site} (u : U.Finite)
    {a m : ℕ} (a0 : 20≤a) (room : boxAround 0 (a*4^m)⊆U)
    (far : Disjoint T (boxAround 0 (a*4^m))) {A : Set Site} {E : Set Config}
    (fin : A.Finite) (loc : SiteLocal A E) (up : IsUpperSet E) :
    (siteLaw critical).real (E∩(wiredMeets U T \ (project (exteriorCoordinates U a) ⁻¹' exteriorBoxRead U a T))) ≤
      (siteLaw critical).real (E∩wiredMeets U T)*(1-c)^m := by
  have h:=missed_coarse_box_needs_all_failures a0 room far
  apply (measureReal_mono (μ:=siteLaw critical) (s₂:=(E∩wiredMeets U T)∩noShield a m)
    (fun w h' => ⟨⟨h'.1,h'.2.1⟩,h h'.2⟩) (measure_ne_top _ _)).trans
  exact harris_noShield_price rs a0 (fin.union u) (loc.inter (wiredMeets_local U T)) (up.inter (wiredMeets_increasing U T))

#print axioms whole_joint_remote_error
end KiwiLean.R404.GPSOccupation
end
