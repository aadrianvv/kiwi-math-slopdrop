import KiwiLean.R404.TriangularPivotalCircuit
import KiwiLean.R404.TriangularEuclideanArmRusso

/-! The finite Margulis--Russo pivotal set is exactly the global
forced-one/forced-zero event on the equilateral arm. -/

namespace KiwiLean.R404.Triangular

open Set Function
open scoped Classical
noncomputable section

private theorem not_iff_of_reverse {P Q : Prop} (hq : Q→P) :
    (¬(P↔Q)) ↔ P∧¬Q := by
  constructor
  · intro hn
    refine ⟨?_,fun q => hn ⟨fun _ => q,hq⟩⟩
    exact Classical.byContradiction (fun h => hn ⟨fun p => (h p).elim,hq⟩)
  · rintro ⟨p,hn⟩ eq
    exact hn (eq.mp p)

theorem readColors_update_site (U : Set Site) (i : U) (ω : Config) (b : Bool) :
    readColors U (Function.update ω i.val b) = Function.update (readColors U ω) i b := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [readColors]
  · have ne : j.val≠i.val := fun h => eq (Subtype.ext h)
    simp [readColors,Function.update_of_ne eq,Function.update_of_ne ne]

theorem arm_update_mono {r : ℝ} {x : Site} {ω : Config}
    (h : EuclideanArm r (Function.update ω x false)) :
    EuclideanArm r (Function.update ω x true) := by
  obtain ⟨z,hz,hzr⟩ := h
  refine ⟨z,mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp hz).mono ?_),hzr⟩
  intro u hu
  by_cases eq : u=x
  · subst u
    simp [openSites]
  · simpa only [openSites,mem_ofPred_eq,Function.update_of_ne eq] using hu

theorem finite_pivotal_iff_armPivotal {r : ℝ} (hr : 0<r) (i : euclideanRussoDisk r) (ω : Config) :
    readColors (euclideanRussoDisk r) ω ∈ KiwiLean.R404.pivotal (euclideanRussoEvent r) i ↔
      armPivotal r i.val ω := by
  have read (ω' : Config) : readColors (euclideanRussoDisk r) ω' ∈ euclideanRussoEvent r ↔
      EuclideanArm r ω' := by
    change ω' ∈ readColors (euclideanRussoDisk r) ⁻¹' euclideanRussoEvent r ↔ _
    rw [euclideanRussoEvent_preimage hr]
    rfl
  change (¬(readColors _ ω ∈ euclideanRussoEvent r ↔
    KiwiLean.R404.flipAt i (readColors _ ω) ∈ euclideanRussoEvent r)) ↔ _
  have switch : KiwiLean.R404.flipAt i (readColors (euclideanRussoDisk r) ω) =
        readColors (euclideanRussoDisk r) (Function.update ω i.val (!ω i.val)) := by
    funext j
    rw [KiwiLean.R404.flipAt]
    by_cases h : j=i
    · subst j
      simp only [Function.update_self,readColors]
    · have h' : j.val≠i.val := fun e => h (Subtype.ext e)
      calc
        _ = readColors (euclideanRussoDisk r) ω j := dite_eq_right h
        _ = _ := (Function.update_of_ne h' _ _).symm
  rw [switch,read,read]
  change (¬ (EuclideanArm r ω ↔ EuclideanArm r (Function.update ω i.val (!ω i.val)))) ↔ _
  have orig : Function.update ω i.val (ω i.val)=ω := Function.update_eq_self _ _
  have mono := arm_update_mono (r:=r) (x:=i.val) (ω:=ω)
  unfold armPivotal
  cases h : ω i.val
  · rw [h] at orig
    have P : EuclideanArm r ω ↔ EuclideanArm r (Function.update ω i.val false) := by rw [orig]
    simp only [P,Bool.not_false]
    exact (not_congr iff_comm).trans (not_iff_of_reverse mono)
  · rw [h] at orig
    have P : EuclideanArm r ω ↔ EuclideanArm r (Function.update ω i.val true) := by rw [orig]
    simp only [P,Bool.not_true]
    exact not_iff_of_reverse mono


#print axioms finite_pivotal_iff_armPivotal

end
end KiwiLean.R404.Triangular

