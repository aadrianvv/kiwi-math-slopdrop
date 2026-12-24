import KiwiLean.R404.Dec23GPSProtectedPhysicalArms
import KiwiLean.R404.Dec23GPSFiniteReadCore

/-! Literal GPS importance and developing-importance events. Scale is
monotone, reads only the finite punctured local box, and the allowing
activation bit of the center can be freely resampled. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal

theorem physical_congr {i : Site} {t : ℕ} {u v : Config} (same : EqOn u v (boxAround i t \ {i})) :
    physicalArms i t u ↔ physicalArms i t v := by
  have move {a b : Config} (eq : EqOn a b (boxAround i t \ {i})) : physicalArms i t a → physicalArms i t b := by
    rintro ⟨A,loc⟩
    refine ⟨{A with colored := ?_},loc⟩
    intro n z hz
    obtain ⟨ne,clr⟩:=A.colored n z hz
    have inB : i+z∈boxAround i t := by
      change latticeDist i (i+z)≤t
      simpa only [add_zero] using ((latticeDist_add_left i 0 z).trans_le (show latticeDist 0 z≤t from loc n hz))
    refine ⟨ne,(eq ⟨inB,fun hit => ne (add_left_cancel (show i+z=i+0 by simpa only [add_zero] using (mem_singleton_iff.mp hit)))⟩).symm.trans clr⟩
  exact ⟨move same,move same.symm⟩

theorem physical_mono {i : Site} {t k : ℕ} (hk : 1≤k) (kt : k≤t) {w : Config} :
    physicalArms i t w → physicalArms i k w := by
  obtain rfl|lt := kt.eq_or_lt
  · exact id
  rintro ⟨A,_⟩
  have clip (n : Fin 4) : ∃z,latticeDist 0 z=k ∧ Walk (A.region n∩boxAround 0 k) (Clock.neighbor (A.direction n)) z := by
    obtain ⟨z,far,W⟩:=A.reaches n
    exact walk_first_hit_radius_prefix W ((adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans hk)
      (fun near => lt.not_ge (far ▸ (show latticeDist 0 z≤k from near)))
  refine ⟨⟨A.direction,A.ordered,A.first,fun n => A.region n∩boxAround 0 k,?_,?_,clip⟩,
    fun _ => inter_subset_right⟩
  · intro j l ne;exact (A.disjoint ne).mono inter_subset_left inter_subset_left
  · exact fun n _ h => A.colored n _ h.1

def importantSites (k : ℕ) (w : Config) : Set Site := {i | physicalArms i k w}

theorem important_meas (i : Site) (t : ℕ) : MeasurableSet {w | i∈importantSites t w} := by
  let S := (finite_boxAround i t).toFinset
  let A : Set (S→Bool) := {v | physicalArms i t (GPSPlane.fill S v)}
  have E : {w | i∈importantSites t w}=S.restrict ⁻¹' A := by
    ext w
    apply physical_congr
    intro j h
    have jb : j∈S := by simpa only [S,Set.Finite.mem_toFinset] using h.1
    simp [GPSPlane.fill,Finset.restrict,jb]
  exact E ▸ (GPSPlane.restrict_law S 0).measurable (Set.to_countable _).measurableSet

def developing (i : Site) (t : ℕ) (w act : Config) : Prop :=
  ∃u : Config,(∀j,j≠i → u j≠w j → act j=true) ∧ physicalArms i t u

theorem developing_local {i : Site} {t : ℕ} {w w' a a' : Config}
    (we : EqOn w w' (boxAround i t \ {i})) (ae : EqOn a a' (boxAround i t \ {i})) :
    developing i t w a ↔ developing i t w' a' := by
  have send {x y b c : Config} (e1 : EqOn x y (boxAround i t \ {i})) (e2 : EqOn b c (boxAround i t \ {i})) :
      developing i t x b → developing i t y c := by
    rintro ⟨U,allowed,hit⟩
    let V (j : Site) := if j∈boxAround i t \ {i} then U j else y j
    refine ⟨V,fun j ne nd => ?_,(physical_congr (fun z hz => by simp only [V,ite_eq_left hz])).mp hit⟩
    by_cases h : j∈boxAround i t \ {i}
    · rw [←e2 h];exact allowed j ne (fun q => nd (by simpa only [V,ite_eq_left h,q] using e1 h))
    · exact (nd (by simp only [V,ite_eq_right h])).elim
  exact ⟨send we ae,send we.symm ae.symm⟩

theorem developing_meas (i : Site) (t : ℕ) : MeasurableSet {p : Config×Config | developing i t p.1 p.2} := by
  let S := (finite_boxAround i t).toFinset
  let view (p : Config × Config) := (S.restrict p.1,S.restrict p.2)
  let A : Set ((S→Bool) × (S→Bool)) := {a | developing i t (GPSPlane.fill S a.1) (GPSPlane.fill S a.2)}
  have eq : {p : Config × Config | developing i t p.1 p.2}=view ⁻¹' A := by
    ext p
    have H (w : Config) : EqOn w (GPSPlane.fill S (S.restrict w)) (boxAround i t \ {i}) := by
      intro j jb
      have jS : j∈S := by simpa only [S,Set.Finite.mem_toFinset] using jb.1
      simp [GPSPlane.fill,jS,Finset.restrict]
    exact developing_local (H p.1) (H p.2)
  have mv : Measurable view := ((GPSPlane.restrict_law S 0).measurable.comp measurable_fst).prodMk
    ((GPSPlane.restrict_law S 0).measurable.comp measurable_snd)
  exact eq ▸ mv (Set.to_countable _).measurableSet

/-- If all four paths land on a local max-radius layer, they also reach
any target *containing* that layer. In particular a finite grid cell
may use its own outer-boundary stopping set by first-exit truncation. -/
theorem reaches_barrier {i : Site} {k : ℕ} {w : Config} (arms : physicalArms i k w)
    (U : Set Site) (barrier : ∀ (a z : Site) (S : Set Site),adjacent 0 a → latticeDist 0 z=k →
      Walk S a z → ∃z'∈U,Walk S a z') : shiftConfig i w ∈ Clock.alternating U := by
  obtain ⟨A,_⟩:=arms
  refine ⟨{A with reaches := ?_}⟩
  intro n
  obtain ⟨z,hz,W⟩:=A.reaches n
  exact barrier _ _ _ (Clock.neighbor_adjacent _) hz W
#print axioms physical_mono
#print axioms developing_meas
end KiwiLean.R404.Triangular.GPSLocal
