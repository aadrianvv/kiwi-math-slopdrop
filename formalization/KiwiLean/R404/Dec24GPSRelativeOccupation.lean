import KiwiLean.R404.Dec24GPSWiredPatternCoupling
import KiwiLean.R404.TriangularArmTranslation

/-! Conditional occupation errors carry a genuine short-arm factor. On
failed common-circuit trials, any surviving occupied site near the block
centre still needs an arm entirely in the independent interior refresh.
The assertion holds simultaneously for any prescribed set of sites. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open scoped ENNReal Classical

def freshArm (r : ℝ) (z : Site) : Set Config :=
  shiftConfig z ⁻¹' {ξ | EuclideanArm r ξ}

theorem freshArm_probability (r : ℝ) (z : Site) :
    (siteLaw critical).real (freshArm r z) = diskProb r :=
  (measurePreserving_shiftConfig critical z).measureReal_preimage (measurableSet_euclideanArm r).nullMeasurableSet

private theorem near_inner {ℓ : ℝ} (lp : 1≤ℓ) : disk ℓ ⊆ inner ℓ :=
  fun _ x => (show _ ≤ ℓ from x).trans (by linarith : ℓ≤50*ℓ+1)

theorem refreshed_occupation_forces_fresh_arm {ℓ : ℝ} (lp : 1≤ℓ) {U : Set Site}
    (sub : inner ℓ ⊆ U) {z : Site} (near : z ∈ disk ℓ) {w ξ : Config}
    (h : z ∈ wired U (refresh (inner ℓ) w ξ)) : ξ ∈ freshArm (49*ℓ) z := by
  obtain ⟨y,out,path⟩ := h
  obtain ⟨e,inside,part,t,away,edge⟩ := walk_to_exit (near_inner lp near) (walk_reverse path)
    (fun h => out (sub h))
  have raw : Walk (openSites ξ) z e := part.mono (fun x hx => by
    have a := hx.1.resolve_right (fun k => k (sub hx.2))
    exact (refresh_in hx.2 w ξ).symm.trans a)
  have shifted : Walk (openSites (shiftConfig z ξ)) 0 (-z+e) := by
    have P := raw.add_left (-z) (V:=openSites (shiftConfig z ξ)) (fun s hs => by
      change ξ (z+(-z+s))=true
      simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ξ s=true from hs))
    simpa only [neg_add_cancel] using P
  have far : 50*ℓ+1<euclideanRadius t := lt_of_not_ge away
  have rim := adjacent_euclideanRadius_le edge
  have tri : euclideanRadius e ≤ euclideanRadius (-z+e)+euclideanRadius z := by
    have E : equilateral (-z+e) + equilateral z = equilateral e := by
      rw [←equilateral_add];congr 1;abel
    simpa only [euclideanRadius,E] using norm_add_le (equilateral (-z+e)) (equilateral z)
  exact ⟨-z+e,mem_originCluster_iff_walk.mpr shifted,
    by linarith only [tri,rim,far,(show euclideanRadius z≤ℓ from near)]⟩

def occupiedSites (U A : Set Site) : Set Config := {w | ∀z∈A, z∈wired U w}
def freshSites (r : ℝ) (A : Set Site) : Set Config := {ξ | ∀z∈A, ξ∈freshArm r z}

theorem occupiedSites_measurable {U : Set Site} (u : U.Finite) (A : Set Site) :
    MeasurableSet (occupiedSites U A) := by
  let f (w : Config) : Bool := decide (w ∈ occupiedSites U A)
  have mf : Measurable f := finite_local_measurable u (fun w v eq => by
    apply decide_eq_decide.mpr
    change (∀ z∈A, z∈wired U w) ↔ (∀ z∈A, z∈wired U v)
    rw [wired_local eq])
  have E : occupiedSites U A = f ⁻¹' {true} := by ext w; simp [f]
  rw [E]
  exact mf (measurableSet_singleton _)

private theorem prob_gap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B D : Set Ω} (eq : ∀ t ∉ D, t ∈ A ↔ t ∈ B) :
    |μ.real A - μ.real B| ≤ μ.real D := by
  have l := (measureReal_mono (μ := μ) (show A ⊆ B ∪ D from
    fun t h => or_iff_not_imp_right.mpr (fun out => (eq t out).mp h))).trans (measureReal_union_le _ _)
  have r := (measureReal_mono (μ := μ) (show B ⊆ A ∪ D from
    fun t h => or_iff_not_imp_right.mpr (fun out => (eq t out).mpr h))).trans (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith only [l],by linarith only [r]⟩

theorem relative_occupation_of_shared_coupling {U V A : Set Site} {ℓ : ℝ}
    (u : U.Finite) (v : V.Finite) (lp : 1 ≤ ℓ) (left : inner ℓ ⊆ U) (right : inner ℓ ⊆ V)
    (near : A ⊆ disk ℓ) {μ ν : Measure Config} {J : Measure (Config × Config)}
    [IsProbabilityMeasure J] (one : MeasurePreserving (refreshed ℓ Prod.fst) (J.prod (siteLaw critical)) μ)
    (two : MeasurePreserving (refreshed ℓ Prod.snd) (J.prod (siteLaw critical)) ν)
    {badEvent : Set (Config × Config)} (shared : ∀p ∉ badEvent, SharedCircuit (inner ℓ) U V p.1 p.2) :
    |μ.real (occupiedSites U A) - ν.real (occupiedSites V A)| ≤
      J.real badEvent * (siteLaw critical).real (freshSites (49*ℓ) A) := by
  let D := badEvent ×ˢ freshSites (49*ℓ) A
  have mass : (J.prod (siteLaw critical)).real D =
      J.real badEvent * (siteLaw critical).real (freshSites (49*ℓ) A) := by
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul];rfl
  have hm := one.measureReal_preimage (occupiedSites_measurable u A).nullMeasurableSet
  have hn := two.measureReal_preimage (occupiedSites_measurable v A).nullMeasurableSet
  rw [←hm,←hn,←mass]
  apply prob_gap
  rintro ⟨p,ξ⟩ good
  by_cases bad : p ∈ badEvent
  · have no : ξ ∉ freshSites (49*ℓ) A := fun h => good ⟨bad,h⟩
    exact iff_of_false (fun h => no (fun z hz => refreshed_occupation_forces_fresh_arm lp left (near hz) (h z hz)))
      (fun h => no (fun z hz => refreshed_occupation_forces_fresh_arm lp right (near hz) (h z hz)))
  · have pat := shared_refreshed_pattern (shared p bad) ξ
    have same (z : Site) (hz : z ∈ A) :
        z ∈ wired U (refresh (inner ℓ) p.1 ξ) ↔ z ∈ wired V (refresh (inner ℓ) p.2 ξ) := by
      simpa only [occupiedPattern,decide_eq_decide] using congrFun pat ⟨z,near_inner lp (near hz)⟩
    exact ⟨fun h z hz => (same z hz).mp (h z hz),fun h z hz => (same z hz).mpr (h z hz)⟩

theorem relative_multisite_occupation {U V A : Set Site} {ℓ : ℝ} (pair : CircuitPair U V ℓ)
    (u : Domain U) (v : Domain V) (lp : 1 ≤ ℓ) (left : inner ℓ ⊆ U) (right : inner ℓ ⊆ V)
    (near : A ⊆ disk ℓ) :
    |(reachLaw U (100*ℓ)).real (occupiedSites U A) -
     (reachLaw V (100*ℓ)).real (occupiedSites V A)| ≤
     pair.error * (siteLaw critical).real (freshSites (49*ℓ) A) := by
  exact relative_occupation_of_shared_coupling u.1 v.1 lp left right near
    (refreshed_marginal u lp pair.left) (refreshed_marginal v lp pair.right) pair.success

#print axioms relative_multisite_occupation
end KiwiLean.R404.GPSOccupation
end
