import KiwiLean.R404.Dec24GPSBlockOccupationMixing

/-! Uniform one-arm mixing persists after fixing arbitrary positive-probability
exterior colours outside the buffer, separately in both domains. We reuse the
rank-16 actual mark-revealing annular trial; the new endpoints are the two
*conditioned* configuration laws, not the unconditioned reach marginals. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R398 (RecordStep subcouple_over_records completedCoupling completedCoupling_isProbability completedCoupling_fst completedCoupling_snd completedCoupling_real_bad_le)
open scoped ENNReal Classical

theorem exterior_record_is_probability {U : Set Site} (u : U.Finite) {L : ℝ} {n : ℕ}
    {μ : Measure Config} (h : ExteriorLaw U L n μ) : IsProbabilityMeasure μ := by
  obtain ⟨g,good,rfl⟩ := h
  have B := (recordAtom_local _ g).measurableSet (finite_exteriorCoordinates u n)
  rw [reachLaw,cond_cond_eq_cond_inter (reach_measurable u L) B]
  exact cond_isProbabilityMeasure good

private theorem boxes {a b : ℕ} (h : a≤b) : boxAround 0 a ⊆ boxAround 0 b :=
  fun _ x => mem_boxAround_zero.mpr ((mem_boxAround_zero.mp x).trans h)

/-- The coupling is uniform even in the prescribed colours arbitrarily
far away. This is stronger than coupling just two unconditioned domains. -/
theorem exterior_record_coupling {p c ℓ : ℝ} (rs : AttachmentRSW p) (search : AnnularSearchRSW c)
    (env : AnnularExteriorGeometry) (lp : 0≤ℓ) {b m : ℕ} (minB : 5≤b)
    (target : disk (100*ℓ) ⊆ boxAround 0 b) (refreshArea : inner ℓ ⊆ boxAround 0 b)
    {U V : Set Site} (u : Domain U) (v : Domain V)
    (inU : boxAround 0 (b*1024^m) ⊆ U) (inV : boxAround 0 (b*1024^m) ⊆ V)
    {μ ν : Measure Config} (one : ExteriorLaw U (100*ℓ) (b*1024^m) μ)
    (two : ExteriorLaw V (100*ℓ) (b*1024^m) ν) :
    ∃ J : Measure (Config × Config), IsProbabilityMeasure J ∧
      MeasurePreserving Prod.fst J μ ∧ MeasurePreserving Prod.snd J ν ∧
      J.real (sharedFailure (inner ℓ) U V) ≤ (circuitFailureFactor p c)^m := by
  let L := 100*ℓ
  let A := inner ℓ
  let cut (k : ℕ) := b*1024^k
  let bad := sharedFailure A U V
  let q := circuitFailureFactor p c
  have L0 : 0≤L := mul_nonneg (by norm_num) lp
  have ⟨q0,q1⟩ := circuitFailureFactor_bounds rs search
  let : IsProbabilityMeasure μ := exterior_record_is_probability u.1 one
  let : IsProbabilityMeasure ν := exterior_record_is_probability v.1 two
  have mbad : MeasurableSet bad := measurable_sharedFailure u.1 v.1
  let P := fun k : ℕ => ExteriorLaw U L (cut k)
  let Q := fun k : ℕ => ExteriorLaw V L (cut k)
  have cut0 : b≤cut 0 := by simp [cut]
  have mono : Monotone cut := fun i j h =>
    Nat.mul_le_mul_left b (Nat.pow_le_pow_right (by decide : 0<1024) h)
  have stage (k : ℕ) (hk : k<m) {s t : Measure Config} (ps : IsProbabilityMeasure s)
      (pt : IsProbabilityMeasure t) (hs : P (k+1) s) (ht : Q (k+1) t) :
      ∃ piece : RecordStep s t bad (P k) (Q k), 1-q≤piece.matched.law.real univ := by
    let := ps
    let := pt
    let n := 4*cut k
    have hc : b≤cut k := cut0.trans (mono (Nat.zero_le _))
    have hn : 20≤n := by dsimp [n]; omega
    have e : n/4=cut k := by dsimp [n]; omega
    have e' : 256*n=cut (k+1) := by dsimp [n,cut]; rw [pow_succ];ring
    have low : boxAround 0 b ⊆ boxAround 0 (n/4) := boxes (e ▸ hc)
    have top : boxAround 0 (256*n) ⊆ boxAround 0 (b*1024^m) := boxes (e' ▸ mono hk)
    obtain ⟨piece,hpiece⟩ := fresh_circuit_step rs search hn (env n hn) (env (256*n) (by omega))
      L0 (target.trans low) (refreshArea.trans low) u.1 v.1 (top.trans inU) (top.trans inV)
      (show ExteriorLaw U L (256*n) s by simpa only [e'] using hs)
      (show ExteriorLaw V L (256*n) t by simpa only [e'] using ht)
    let Goal := fun j : ℕ => ∃ out : RecordStep s t bad (ExteriorLaw U L j) (ExteriorLaw V L j),
      1-q≤out.matched.law.real univ
    have now : Goal (n/4) := ⟨piece,by
      have prod0 : 0≤p^2*c^3 := mul_nonneg (sq_nonneg p) (pow_nonneg search.pos.le 3)
      unfold q circuitFailureFactor;linarith only [hpiece,prod0]⟩
    exact (congrArg Goal e).mp now
  obtain ⟨S,hS⟩ := subcouple_over_records mbad q0.le q1.le P Q stage m le_rfl
    (inferInstance : IsProbabilityMeasure μ) (inferInstance : IsProbabilityMeasure ν) one two
  refine ⟨completedCoupling μ ν S.law,completedCoupling_isProbability μ ν S.law S.left S.right,
    completedCoupling_fst μ ν S.law S.left S.right,completedCoupling_snd μ ν S.law S.left S.right,?_⟩
  exact (completedCoupling_real_bad_le μ ν S.law S.left S.right S.null).trans (by linarith only [hS])

#print axioms exterior_record_coupling
end KiwiLean.R404.GPSOccupation
end
