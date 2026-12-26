import KiwiLean.R404.DriveWatch

/-! Choose the angular threshold sufficiently large to absorb
the error in the inverse-distance occupation estimate. The resulting
bounds hold on the very same plans as the driver estimates. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem envelope_exists {A M b q : ℝ} (ap : 0 ≤ A) (mp : 6 ≤ M) (qp : 0 < q) :
    ∃ K C R : ℝ, 36 ≤ K ∧ A ≤ K ∧ 0 < C ∧ ∀ U : Set Site, Domain U → R ≤ radius U →
      ∀ P : Plan U (radius U ^ (-q)) K A M b, Controlled P.trace (radius U ^ (-q)) b C := by
  obtain ⟨r,J,reg⟩ := exists_uniform regular_mem ap
  obtain ⟨s,I,sk⟩ := exists_uniform skew_mem ap
  let D := measuredK A J I
  have dp : 0 ≤ D := ap.trans (measured_ge ap reg.error sk.error)
  let K := max 36 (max (50*D) (drivingD D / speedC))
  have large : 36 ≤ K := le_max_left _ _
  obtain ⟨kD,kc⟩ := max_le_iff.mp
    (show max (50*D) (drivingD D / speedC) ≤ K from le_max_right _ _)
  have kp : 1 ≤ K := by linarith
  have cp := speedC_pos
  have h := (div_le_iff₀ cp).mp kc
  let C := envelope K (drivingD D) speedC (max M (occK K (drivingD D) speedC))
  have pos : 0 < C := lt_max_of_lt_left (by positivity)
  obtain ⟨R,ok⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((fine_mesh qp (lt_min reg.positive sk.positive)).and
      ((mesh_small qp (by linarith : 1 ≤ 2*K)).and (Peel.thin qp))))
  refine ⟨K,C,R,large,(show A ≤ D from measured_ge ap reg.error sk.error).trans (by linarith),pos,?_⟩
  intro U dom big P
  obtain ⟨rp,test,thin,tiny⟩ := ok _ big
  have p := zero_lt_one.trans_le rp
  have ep : 0 < radius U ^ (-q) := by positivity
  have m := mesh_pos ep
  have small := rpow_le_one_of_one_le_of_nonpos rp (by linarith : -q ≤ 0)
  have low : 2*K*mesh (radius U^(-q)) ≤ radius U^(-q) := by linarith only [thin,ep]
  have rev := (P.frontier dom).revealed dom.1 ep tiny mp
  have drv : DrivingTrace P.trace (radius U^(-q)) K D M b :=
    ⟨rev.start,fun i a => (rev.reveal i a).inspected.driving (P.trace.testable dom.1 i)
      ep ap reg sk test,rev.capture⟩
  have mt := drv.motionTrace dom.1 rp ep small kp dp (by linarith only [kD,dp]) low
    (by linarith only [small,thin,mul_le_mul_of_nonneg_right kD m.le])
  have rt := mt.realTrace dom.1 rp ep small kp cp (dp.trans (drivingD_ge dp))
    (by unfold width;linarith only [small,thin]) (by linarith only [h])
  exact rt.controlled dom.1 rp ep small kp low cp

#print axioms envelope_exists

end
end KiwiLean.R404.Triangular.Drive
