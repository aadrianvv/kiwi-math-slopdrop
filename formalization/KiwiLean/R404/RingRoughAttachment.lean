import KiwiLean.R404.RingRoughMissTriple
import KiwiLean.R398.HalfRingComplete

/-! # Simultaneous local attachment to the exposed boundary

The probability bound holds for every large simply connected board. On
one high probability event, for both colours, every macroscopic component
approaching any boundary mark admits a same-colour path from the incoming
site to an exposed tile without leaving the indicated chart neighbourhood.
The boundary mark, component, and incoming site may all be selected after
seeing the configuration. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology

theorem critical_rough_three_arms {b ε : ℝ} (bp : 0 < b) (ep : 0 < ε) :
    ∃ r M : ℝ, 0 < r ∧ ∀ {V : Set Site}, Domain V → M ≤ radius V → ∀ D : Pointed V,
      (siteLaw critical).real (D.tripleRim r b) < ε :=
  uniform_rough_three_arms ringGap bp ep

def localAttachment {V : Set Site} (D : Pointed V) (h b : ℝ) (ω : Config) : Prop :=
  ∀ (t : ℝ) (x y : Site), D.tipDist t x ≤ h → b ≤ D.tipDist t y →
    Walk (openSites ω ∩ V) x y →
      ∃ z v, Exposed V z v ∧ Walk ((openSites ω ∩ V) ∩ {i | D.tipDist t i ≤ b}) x z

theorem attachment_outside_triples {V : Set Site} (D : Pointed V) (dom : Domain V)
    {h b r : ℝ} (hp : 0 ≤ h) (bp : 0 < b)
    (spare : h+3*(tileConstant*(radius V)^(-holder)) ≤ min r (b/8))
    (tiny : 16*(tileConstant*(radius V)^(-holder)) ≤ b)
    {ω : Config} (safe : ω ∉ D.tripleRim r (b/8)) : D.localAttachment h b ω := by
  intro t x y near far bright
  let B := {z | ∃ v, Exposed V z v}
  have wall : LinearWallData V B (D.tipDist t) h (b/2) (tileConstant*(radius V)^(-holder)) := by
    refine ⟨D.tipDist_mesh t,?_,?_,?_⟩
    · intro z hz v out adj
      exact ⟨v,hz.1,out,adj⟩
    · intro i vi close
      exact D.true_near_connector_at t hp le_rfl vi close
    intro i vi
    exact D.linear_far_wall_connector t vi
  by_contra fail
  apply safe
  refine ⟨t,local_miss_forces_triple dom wall bp
    (mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)).le spare tiny near far bright ?_⟩
  rintro z ⟨v,edge⟩ path
  exact fail ⟨z,v,edge,path⟩

theorem critical_rough_attachment {b ε : ℝ} (bp : 0 < b) (ep : 0 < ε) :
    ∃ h M : ℝ, 0 < h ∧ ∀ {V : Set Site}, Domain V → M ≤ radius V → ∀ D : Pointed V,
      (siteLaw critical).real
        {ω | ¬ (D.localAttachment h b ω ∧ D.localAttachment h b (flipColors ω))} < ε := by
  obtain ⟨r,M,rp,triples⟩ := critical_rough_three_arms (show 0 < b/8 by positivity) ep
  let h := min r (b/8)/2
  have hp : 0 < h := half_pos (lt_min rp (by positivity))
  have vanish : Tendsto (fun u : ℝ => 3*(tileConstant*u^(-holder))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (3:ℝ)
  obtain ⟨L,mesh⟩ := eventually_atTop.mp (vanish.eventually_lt_const hp)
  refine ⟨h,max M L,hp,?_⟩
  intro V dom vm D
  have fine := mesh (radius V) (max_le_iff.mp vm).2
  have spare : h+3*(tileConstant*(radius V)^(-holder)) ≤ min r (b/8) := by
    unfold h at fine ⊢
    linarith only [fine]
  have tiny : 16*(tileConstant*(radius V)^(-holder)) ≤ b := by
    linarith only [spare.trans (min_le_right ..),hp,bp]
  refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _))
    (triples dom (max_le_iff.mp vm).1 D)
  intro ω fail
  by_contra bad
  have flip : flipColors ω ∉ D.tripleRim r (b/8) := by
    rintro ⟨t,hit⟩
    apply bad
    refine ⟨t,?_⟩
    let A := arm V (D.tipDist t) r (b/8)
    change flipColors ω ∈ Shore.rimSignedSpare A A at hit
    rcases hit with one | two
    · exact Or.inr one
    change flipColors (flipColors ω) ∈ Shore.rimWhiteSpare A A at two
    rw [Shore.rim_flip_involutive ω] at two
    exact Or.inl two
  exact fail ⟨D.attachment_outside_triples dom hp.le bp spare tiny bad,
    D.attachment_outside_triples dom hp.le bp spare tiny flip⟩

#print axioms critical_rough_three_arms
#print axioms critical_rough_attachment
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
