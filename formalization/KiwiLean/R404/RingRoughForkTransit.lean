import KiwiLean.R404.RingRoughForkPrice
import KiwiLean.R404.RingRoughCapFork

/-! Any simple transit near the rim between two distant terminals
produces a pair of disjoint bright witnesses, even if the deep core was
repainted. Only the original spins up to the first exit are needed. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Real Cardy Boundary KiwiLean.R404 KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.Pivotal

def rimAgreement {V : Set Site} (D : Pointed V) (W : Set Site) (ω : Config) : Prop :=
  ∀ x ∈ V, ∀ t, D.tipDist t x ≤ 1/4 → (x ∈ W ↔ x ∈ openSites ω)

theorem force_rim_arm {V W U : Set Site} (D : Pointed V) {ω : Config}
    (same : D.rimAgreement W ω) {t h b : ℝ} (hb : h ≤ b)
    (room : b+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    (sub : U ⊆ W ∩ V) {x y : Site} (near : D.tipDist t x ≤ h) (far : b < D.tipDist t y)
    (path : Walk U x y) : ColorForces U ω (arm V (D.tipDist t) h b) := by
  intro ν eq
  have literal (i : Site) (ui : i ∈ U) (low : D.tipDist t i ≤ 1/4) : i ∈ openSites ν ∩ V :=
    ⟨(eq ui).trans ((same i (sub ui).2 t low).mp (sub ui).1),(sub ui).2⟩
  rcases path.stay_or_first_exit (D:={i | D.tipDist t i ≤ b}) (near.trans hb) with
    stay | ⟨i,j,track,step,uj,out⟩
  · exact (far.not_ge (Walk.target_mem stay).2).elim
  have pay := (abs_le.mp (D.tipDist_mesh t i (sub (Walk.target_mem track).1).2 j (sub uj).2 step)).2
  unfold localError at pay
  have low : D.tipDist t i ≤ b := (Walk.target_mem track).2
  have cap : D.tipDist t j ≤ 1/4 := by linarith only [pay,low,room]
  have bd : b ≤ 1/4 := by
    have e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos (-holder))
    linarith only [e,room]
  exact ⟨x,j,near,(lt_of_not_ge out).le,
    (track.mono (fun _ hz => literal _ hz.1 (hz.2.trans bd))).tail step (literal j uj cap)⟩

theorem transit_in_fork {V W : Set Site} (D : Pointed V) {ω : Config}
    (same : D.rimAgreement W ω) {t h b : ℝ} (hb : h ≤ b)
    (room : b+2*(tileConstant*(radius V)^(-holder)) ≤ 1/4)
    {x y z : Site} {p : latticeWalkGraph.Walk x y}
    (simple : p.IsPath) (inside : ∀ v ∈ p.support, v ∈ W ∩ V)
    (left : b < D.tipDist t x) (right : b < D.tipDist t y) (used : z ∈ p.support)
    (near : D.tipDist t z+2*(tileConstant*(radius V)^(-holder)) ≤ h) :
    z ∈ D.forkZone h b ω := by
  have e := mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos (-holder))
  have start : D.tipDist t z ≤ h := by linarith only [near,e]
  obtain ⟨k,ak,bound⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp used
  have lt : k < p.length := by
    by_contra! no
    have stop : y = z := by rwa [le_antisymm bound no,p.getVert_length] at ak
    exact right.not_ge (stop.symm ▸ (start.trans hb))
  have edge : adjacent z (p.getVert (k+1)) := by
    rw [← ak]
    exact p.adj_getVert_succ lt
  have pay := (abs_le.mp (D.tipDist_mesh t z (inside _ used).2 _
    (inside _ (p.getVert_mem_support (k+1))).2 edge)).2
  unfold localError at pay
  have next : D.tipDist t (p.getVert (k+1)) ≤ h := by linarith only [near,pay]
  have side (I : Set ℕ) : p.getVert '' I ⊆ W ∩ V := by
    rintro _ ⟨j,_,rfl⟩
    exact inside _ (p.getVert_mem_support j)
  have l := (walk_interval p (Nat.zero_le k) bound).symm
  have r := walk_interval p (show k+1 ≤ p.length from lt) le_rfl
  rw [ak,p.getVert_zero] at l
  rw [p.getVert_length] at r
  refine ⟨(inside _ used).2,t,start,_,_,?_,D.force_rim_arm same hb room (side _) start left l,
    D.force_rim_arm same hb room (side _) next right r⟩
  apply disjoint_left.mpr
  rintro v ⟨i,hi,iv⟩ ⟨j,hj,jv⟩
  have ij := simple.getVert_injOn (hi.2.trans bound) hj.2 (iv.trans jv.symm)
  exact (not_le_of_gt (show i < j from (lt_of_le_of_lt hi.2 (Nat.lt_of_succ_le hj.1)))) ij.ge

#print axioms transit_in_fork
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
