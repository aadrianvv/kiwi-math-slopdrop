import KiwiLean.R404.Dec23GPSLocalImportant
import KiwiLean.R404.Dec23NolinRelaxedBoundary

/-! A wildcard hole turns *every* discrete annular multiscale test into
the same single-hex geometry. All colors in the inner box may be freely
filled, hence the event reads exactly a subset of the annulus. At zero
activation, its probability is bounded by the actual finite union of
Nolin's endpoint-relaxed polychromatic words, not by an exponent premise
about a new marked event. -/
noncomputable section
open Real Set Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical BigOperators
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def band (i : Site) (s t : ℕ) := boxAround i t \ boxAround i s
def wildcard (i : Site) (s t : ℕ) (u active : Config) : Prop :=
  ∃v : Config,(∀z,z∉boxAround i s→v z≠u z→active z=true) ∧ physicalArms i t v

theorem wildcard_local {i : Site} {s t : ℕ} {u u' a a' : Config} (same : EqOn u u' (band i s t))
    (gate : EqOn a a' (band i s t)) : wildcard i s t u a ↔ wildcard i s t u' a' := by
  have move {v w m n : Config} (state : EqOn v w (band i s t)) (bit : EqOn m n (band i s t)) :
      wildcard i s t v m → wildcard i s t w n := by
    rintro ⟨x,ok,arm⟩
    let y (z : Site) := if z∈boxAround i t then x z else w z
    refine ⟨y,fun z far delta => ?_,(physical_congr (v:=y) (fun z hz => by simp only [y,ite_eq_left hz.1])).mp arm⟩
    by_cases h : z∈boxAround i t
    · have hz : z∈band i s t := ⟨h,far⟩
      rw [←bit hz]
      exact ok _ far (fun eq => delta (by simpa only [y,ite_eq_left h,eq] using state hz))
    · exact (delta (ite_eq_right h)).elim
  exact ⟨move same gate,move same.symm gate.symm⟩

theorem wildcard_crop {i : Site} {s S t T : ℕ} {u a : Config} (inner : s≤S) (op : 1≤T) (outer : T≤t) :
    wildcard i s t u a → wildcard i S T u a := by
  rintro ⟨v,ok,arms⟩
  exact ⟨v,fun z out diff => ok z (fun h => out ((show latticeDist i z≤s from h).trans inner)) diff,
    physical_mono op outer arms⟩

/-- At the microscopic innermost radius there is one unread central site. -/
theorem wildcard_center (i : Site) (t : ℕ) (u a : Config) :
    wildcard i 0 t u a ↔ developing i t u a := by
  have eq {z : Site} : z∈boxAround i 0 ↔ z=i := by
    change siteRadius (z-i)≤0 ↔ _
    obtain ⟨x,y⟩:=i;obtain ⟨p,q⟩:=z
    simp [siteRadius,Prod.ext_iff,sub_eq_zero]
  unfold wildcard developing
  simp_rw [eq]

theorem wildcard_meas (i : Site) (s t : ℕ) :
    MeasurableSet {p : Config×Config | wildcard i s t p.1 p.2} := by
  let S:=((finite_boxAround i t).subset (sdiff_subset (t:=boxAround i s))).toFinset
  let M (p : Config×Config) := (S.restrict p.1,S.restrict p.2)
  let A : Set ((S→Bool)×(S→Bool)) := {p | wildcard i s t (GPSPlane.fill S p.1) (GPSPlane.fill S p.2)}
  have me (u : Config) : EqOn u (GPSPlane.fill S (S.restrict u)) (band i s t) := by
    intro z h
    have mem : z∈S := by simpa only [S,Set.Finite.mem_toFinset,band] using h
    simp [GPSPlane.fill,Finset.restrict,mem]
  have eq : {p : Config×Config | wildcard i s t p.1 p.2}=M ⁻¹' A := by
    ext p;exact wildcard_local (me p.1) (me p.2)
  have read : Measurable M := ((GPSPlane.restrict_law S 0).measurable.comp measurable_fst).prodMk
    ((GPSPlane.restrict_law S 0).measurable.comp measurable_snd)
  exact eq ▸ read (Set.to_countable _).measurableSet

theorem witness_to_mixed {i : Site} {s t : ℕ} (sp : 1≤s) (wide : s+1<t) {ω : Config} (arm : physicalArms i t ω) :
    ∃σ : Nolin.MixedWord 4,shiftConfig i ω∈Nolin.relaxedEvent σ s t := by
  obtain ⟨A,loc⟩:=arm
  let u := shiftConfig i ω
  let col (j : Fin 4) := Clock.parityColor A.first j
  let C (j : Fin 4) := {z | u z=col j}
  choose y far W using A.reaches
  let B : ColorArmBundle (Fin 4) C 0 s t := ⟨A.region,(fun j => Clock.neighbor (A.direction j)),y,A.disjoint,
    (fun j z h => ⟨(A.colored j z h).2,loc j h⟩), (fun j => (adjacent_latticeDist_le_one (Clock.neighbor_adjacent _)).trans sp),far,W⟩
  have mixed (val : Bool) : ∃n,col n=val := by
    by_cases e : A.first=val
    · exact ⟨0,e⟩
    · exact ⟨1,by change (!A.first)=val;cases f : A.first <;> cases val <;> simp_all⟩
  obtain ⟨σ,hit⟩:=Nolin.relaxed_of_bundle (Equiv.refl _) wide C B col (mixed _) (mixed _) (fun _ _ h => h)
  exact ⟨σ,by simpa only [show shiftConfig 0 u=u by funext z;simp [shiftConfig]] using hit⟩

theorem static_mixed_bound {i : Site} {s t : ℕ} (sp : 1≤s) (wide : s+1<t) {ω : Config}
    (h : wildcard i s t ω (fun _ => false)) :
    ∃σ : Nolin.MixedWord 4,shiftConfig i ω∈Nolin.relaxedEvent σ s t := by
  obtain ⟨v,allowed,arm⟩:=h
  obtain ⟨σ,⟨A⟩⟩:=witness_to_mixed (s:=s) sp wide arm
  refine ⟨σ,⟨{A with colored:=?_}⟩⟩
  intro j u hu
  obtain ⟨inner,outer,col⟩:=A.colored j u hu
  have f : i+u∉boxAround i s := by
    intro h
    have le : latticeDist (i+0) (i+u)≤s := by simpa only [add_zero] using (show latticeDist i (i+u)≤s from h)
    rw [latticeDist_add_left,latticeDist,sub_zero] at le
    omega
  have eq : v (i+u)=ω (i+u) := by by_contra n;exact Bool.noConfusion (allowed _ f n)
  exact ⟨inner,outer,eq.symm.trans col⟩

#print axioms wildcard_crop
#print axioms static_mixed_bound
end KiwiLean.R404.Triangular.GPSLocal
