import KiwiLean.R404.Dec23GPSCenteredRiskCore
import KiwiLean.R404.Dec23GPSOwnBitCore
import KiwiLean.R404.Dec23GPSUnstablePivot

/-! Localized one-bit exposure in GPS, Lemma 8.5. If an initially non-k-important
site develops physical four arms to t≥k under allowed switches, then a different
activated site *in its punctured k-box* is pivotal for those physical four arms
in an allowed intermediate configuration. The activation at the second site
can be factored out exactly. There is no assumption on ordering the marks,
independence between initial importance and the environment, or monotonicity
of the alternating-arm event. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSCutoff

def nearSites (i : Site) (k : ℕ) := ((finite_boxAround i k).toFinset).erase i

theorem mem_near (i j : Site) (k : ℕ) : j∈nearSites i k ↔ j∈boxAround i k \ {i} := by
  simp only [nearSites,Finset.mem_erase,Set.Finite.mem_toFinset,Set.mem_sdiff,mem_singleton_iff,and_comm]

def armSwitch (i j : Site) (t : ℕ) (w act : Config) : Prop :=
  ∃v : Config,(∀h,h≠i→h≠j→v h≠w h→act h=true) ∧ v∈pivotal {a | physicalArms i t a} j

theorem localized_exposure {i : Site} {k t : ℕ} (kp : 1≤k) (kt : k≤t) {w a : Config}
    (initial : ¬physicalArms i k w) (developed : developing i t w a) :
    ∃j∈nearSites i k,a j=true ∧ armSwitch i j t w a := by
  obtain ⟨u,possible,yes⟩:=developed
  let S:=nearSites i k
  let x:=mixture S u w
  have inside {z : Site} (h : z∈S) : x z=w z := ite_eq_left h
  have mixed : mixture S x u=u := by
    funext j
    by_cases h : j∈S <;> simp [mixture,x,h]
  have no : ¬physicalArms i t x := fun hit => initial ((physical_congr (fun z hz => inside ((mem_near i z k).mpr hz))).mp (physical_mono kp kt hit))
  obtain ⟨j,hj,ne,v,mix,p⟩ := intermediate_flip {z | physicalArms i t z} S x u (fun eq => no (eq.mpr (mixed.symm ▸ yes)))
  have off : j≠i := ((mem_near i j k).mp hj).2
  have aj := possible j off (fun e => ne ((inside hj).trans e.symm))
  refine ⟨j,hj,aj,v,fun h ni _ dif => ?_,p⟩
  rcases mix h with e|e
  · by_cases s : h∈S
    · exact (dif (e.trans (inside s))).elim
    · exact possible h ni (fun uu => dif (e.trans ((ite_eq_right s).trans uu)))
  · exact possible h ni (fun uu => dif (e.trans uu))

theorem physical_pivotal_congr {i j : Site} {t : ℕ} {u v : Config} (same : EqOn u v (boxAround i t \ {i})) :
    u∈pivotal {a | physicalArms i t a} j ↔ v∈pivotal {a | physicalArms i t a} j := by
  apply not_congr
  apply iff_congr (physical_congr same)
  apply physical_congr
  intro z hz
  by_cases e : z=j
  · subst z;simp only [flipAt,Function.update_self,same hz]
  · have ne (w : Config) : flipAt j w z=w z := by
      unfold flipAt Function.update
      split
      · rename_i eq;exact (e eq).elim
      · rfl
    exact (ne u).trans ((same hz).trans (ne v).symm)

theorem armSwitch_local {i j : Site} {t : ℕ} {u v a b : Config} (env : EqOn u v (boxAround i t \ {i}))
    (bits : ∀z∈boxAround i t \ {i}, z≠j→a z=b z) :
    armSwitch i j t u a ↔ armSwitch i j t v b := by
  have lift {w y c d : Config} (eq : EqOn w y (boxAround i t \ {i}))
      (qb : ∀z∈boxAround i t \ {i}, z≠j→c z=d z) : armSwitch i j t w c → armSwitch i j t y d := by
    rintro ⟨z,ok,hit⟩
    let V (h : Site) := if h∈boxAround i t \ {i} then z h else y h
    refine ⟨V,fun h ni nj diff => ?_,(physical_pivotal_congr (fun h hh => by simp only [V,ite_eq_left hh])).mp hit⟩
    by_cases H : h∈boxAround i t \ {i}
    · rw [←qb _ H nj];exact ok h ni nj (fun e => diff (by simpa only [V,ite_eq_left H,e] using eq H))
    · exact (diff (by simp only [V,ite_eq_right H])).elim
  exact ⟨lift env bits,lift env.symm (fun z h n => (bits z h n).symm)⟩

theorem armSwitch_meas (i j : Site) (t : ℕ) : MeasurableSet {p : Config×Config | armSwitch i j t p.1 p.2} := by
  let S := (finite_boxAround i t).toFinset
  let read (p : Config×Config) := (S.restrict p.1,S.restrict p.2)
  let A : Set ((S→Bool)×(S→Bool)) := {p | armSwitch i j t (GPSPlane.fill S p.1) (GPSPlane.fill S p.2)}
  have v (w : Config) : EqOn w (GPSPlane.fill S (S.restrict w)) (boxAround i t \ {i}) := by
    intro z h
    have mem : z∈S := by simpa only [S,Set.Finite.mem_toFinset] using h.1
    simp [GPSPlane.fill,Finset.restrict,mem]
  have eq : {p : Config×Config | armSwitch i j t p.1 p.2}=read ⁻¹' A := by
    ext p;exact armSwitch_local (v p.1) (fun _ hz _ => v p.2 hz)
  have mr : Measurable read := ((GPSPlane.restrict_law S 0).measurable.comp measurable_fst).prodMk
    ((GPSPlane.restrict_law S 0).measurable.comp measurable_snd)
  exact eq ▸ mr (Set.to_countable _).measurableSet
end KiwiLean.R404.Triangular.GPSLocal

namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSLocal
private theorem integrate_risk (q : Bias) (S : Set (Config × Config)) (ms : MeasurableSet S) :
    ((siteLaw half).prod (siteLaw q)).real S=∫w,(siteLaw q).real (Prod.mk w ⁻¹' S) ∂siteLaw half := by
  rw [measureReal_def,Measure.prod_apply ms]
  exact (integral_toReal (measurable_measure_prodMk_left ms).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

theorem origin_two_pivot_price {k t : ℕ} (kp : 1≤k) (kt : k≤t) (q : Bias) :
    originRisk k t q≤q.val*∑j : nearSites 0 k, ((siteLaw half).prod (siteLaw q)).real
      {p : Config×Config | armSwitch 0 j t p.1 p.2} := by
  let C (j : Site) := {p : Config×Config | armSwitch 0 j t p.1 p.2}
  let A (j : Site) := {p : Config×Config | p.2 j=true}
  have ma (j : Site) : MeasurableSet (A j) := by
    change MeasurableSet ((fun p : Config × Config => p.2 j) ⁻¹' ({true} : Set Bool))
    exact ((measurable_pi_apply j).comp measurable_snd) (measurableSet_singleton true)
  let μ := (siteLaw half).prod (siteLaw q)
  have cost (j : Site) : μ.real (A j∩ C j)=q.val*μ.real (C j) := by
    rw [integrate_risk q _ ((ma j).inter (armSwitch_meas 0 j t)),integrate_risk q _ (armSwitch_meas 0 j t),←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
    apply own_bit_factor j q _ (measurable_prodMk_left (armSwitch_meas 0 j t))
    intro a b same
    exact armSwitch_local (fun _ _ => rfl) (fun z _ ne => same z ne)
  have sub : angularRisk 0 t (importantSites k)⊆⋃j : nearSites 0 k,A j∩ C j := by
    intro p risk
    obtain ⟨j,hj,aj,ex⟩:=localized_exposure kp kt risk.1 risk.2
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,aj,ex⟩
  refine ((measureReal_mono (μ:=μ) sub).trans (measureReal_iUnion_fintype_le _)).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => cost j.val
#print axioms localized_exposure
#print axioms origin_two_pivot_price
end KiwiLean.R404.Triangular.GPSPlane
