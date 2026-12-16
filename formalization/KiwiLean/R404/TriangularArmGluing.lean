import KiwiLean.R404.TriangularPivotalUpperBasics
import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R398.StripRSWUnconditional

/-!
# Controlling annular arms by point arms at the larger parameter

For any site parameter p, replace it by max(p, 1/2). Harris then
allows gluing an annular arm to an inner source arm through a
surrounding circuit. The cost of the two extra events is bounded
below using the critical law alone.
-/

namespace KiwiLean.R404.Triangular.Pivotal

open KiwiLean.R398.Arm MeasureTheory Set
open scoped ENNReal Classical
noncomputable section

variable {p q : Icc (0:ℝ) 1}

theorem ReadsSites.asColors {U : Set Site} {E : Set Config} (read : ReadsSites U E) :
    ReadsColors U E :=
  fun _ _ h => read _ _ (fun _ hx => h hx)

/-- Monotonicity in the Bernoulli parameter for a finite increasing
event, obtained here directly from the finite Russo identity. -/
theorem ReadsSites.mono_prob {U : Set Site} {E : Set Config} (read : ReadsSites U E)
    (fin : U.Finite) (inc : IncreasingColors E) (pq : (p:ℝ) ≤ q) :
    (siteLaw p).real E ≤ (siteLaw q).real E := by
  rcases pq.eq_or_lt with h|h
  · rw [show p = q from Subtype.ext h]
  let _ : Fintype U := fin.fintype
  let S := {bits : U → Bool | fillBits U bits ∈ E}
  have localInc : IncreasingColors S := by
    intro a b hb h
    exact inc hb (by
      intro i hi
      by_cases hx : i ∈ U
      · simp only [fillBits,dite_eq_left hx] at hi ⊢
        exact h _ hi
      simp [fillBits,hx] at hi)
  have readEq (u : Icc (0:ℝ) 1) : (siteLaw u).real E = (finiteColorLaw u).real S := by
    rw [read.preimage,← map_measureReal_apply (measurePreserving_readColors U u).measurable
      (Set.to_countable _).measurableSet,(measurePreserving_readColors U u).map_eq]
    rfl
  obtain ⟨v,_,eq⟩ := finiteColorLaw_diff_russo S localInc p q h
  rw [readEq,readEq,← sub_nonneg,eq]
  exact mul_nonneg (sub_nonneg.mpr h.le) (Finset.sum_nonneg fun _ _ => measureReal_nonneg)

private theorem full_increasing (t : ℕ) : IncreasingColors (fullPlaneArm 0 t) := by
  rintro ω ν ⟨x,hx,w⟩ inc
  exact ⟨x,hx,w.mono (fun i hi => inc i hi)⟩

private theorem ann_increasing (s t : ℕ) :
    IncreasingColors {ω | OpenAnnulus ω 0 s t} := by
  rintro ω ν ⟨x,y,hx,hy,w⟩ inc
  refine ⟨x,y,hx,hy,w.mono ?_⟩
  exact fun i hi => ⟨inc i hi.1,hi.2⟩

private theorem circ_increasing (s : ℕ) : IncreasingColors (openCircuit (9*s) (20*s)) := by
  rintro ω ν ⟨C,hC,h⟩ inc
  refine ⟨C,hC,fun i hi => ?_⟩
  obtain ⟨l,u,b⟩ := h i hi
  exact ⟨l,u,inc i b⟩

private theorem glued_subset {s t : ℕ} (st : 20*s < t) :
    (fullPlaneArm 0 (20*s+1) ∩ openCircuit (9*s) (20*s)) ∩
      {ω | OpenAnnulus ω 0 s t} ⊆ fullPlaneArm 0 t := by
  rintro ω ⟨⟨⟨z,hz,wz⟩,C,wrap,h⟩,x,y,hx,hy,w⟩
  obtain ⟨inner,outer⟩ := C.annular_inside_sandwich wrap
    (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
  have outZ : z ∉ C.inside 0 := by
    intro v
    have le : latticeDist 0 z ≤ 20*s := outer v
    omega
  have outY : y ∉ C.inside 0 := by
    intro v
    have le : latticeDist 0 y ≤ 20*s := outer v
    omega
  have inX : x ∈ C.inside 0 := inner (show latticeDist 0 x ≤ 9*s by omega)
  obtain ⟨a,ha,wa⟩ := walk_hits_circuit wz (C.center_mem_inside wrap.1) outZ
  obtain ⟨b,hb,wb⟩ := walk_hits_circuit w inX outY
  have ab : Walk (openSites ω) a b := (C.walk_vertices ha hb).mono (fun i hi => (h i hi).2.2)
  exact ⟨y,hy.ge,(wa.trans ab).trans (((walk_reverse wb).trans w).mono inter_subset_left)⟩

theorem annular_by_point {s t : ℕ} (st : 20*s < t)
    (pq : (p:ℝ) ≤ q) (cq : (critical:ℝ) ≤ q) :
    (siteLaw critical).real (fullPlaneArm 0 (20*s+1)) *
        (siteLaw critical).real (openCircuit (9*s) (20*s)) *
        (siteLaw p).real {ω | OpenAnnulus ω 0 s t} ≤ (siteLaw q).real (fullPlaneArm 0 t) := by
  have A := reads_fullPlaneArm 0 (20*s+1)
  have B : ReadsSites (boxAround 0 (20*s)) (openCircuit (9*s) (20*s)) :=
    fun _ _ h => openCircuit_local _ _ h
  have D := reads_openAnnulus 0 s t
  have a := finite_boxAround 0 (20*s+1)
  have b := finite_boxAround 0 (20*s)
  have d := (finite_boxAround 0 t).subset
    (inter_subset_left (s := boxAround 0 t) (t := (boxAround 0 (s-1))ᶜ))
  have g := mul_le_mul (A.mono_prob a (full_increasing _) cq)
    (B.mono_prob b (circ_increasing _) cq) measureReal_nonneg measureReal_nonneg
  have f := g.trans (siteLaw_finite_harris q a b A.asColors B.asColors
    (full_increasing _) (circ_increasing _))
  have z := mul_le_mul f (D.mono_prob d (ann_increasing _ _) pq)
    measureReal_nonneg measureReal_nonneg
  exact (z.trans (siteLaw_finite_harris q (a.union b) d (A.inter B).asColors D.asColors
    ((full_increasing _).inter (circ_increasing _)) (ann_increasing _ _))).trans
      (measureReal_mono (glued_subset st))

end
end KiwiLean.R404.Triangular.Pivotal
