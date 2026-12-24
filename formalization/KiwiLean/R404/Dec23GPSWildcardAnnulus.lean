import KiwiLean.R404.Dec23GPSWildcardCore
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
