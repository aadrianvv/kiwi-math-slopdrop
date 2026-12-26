import KiwiLean.S0003.ClosedObservationEpigraph
import KiwiLean.S0003.ClosedCoreShiftedResolvent
/-! An actual bounded observation adds precisely its squared norm to the
closed quadratic energy. There is no density or regularity assumption on
the obstacle and no appeal to a formal Schrödinger operator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
open scoped RealInnerProductSpace
variable {H J :Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] {G:Set (H×ℝ)}

def ambientPolar (G:Set (H×ℝ)) (u v:H):ℝ:=(closedEnergy G (u+v)-closedEnergy G (u-v))/4

theorem soft_domain_read (h:QuadraticCore G) (L:H→L[ℝ] J) (a:ℝ) (an:0≤a) (u:H) :
    u∈(softObservationCore h.closed L a an).domain ↔ u∈h.domain := by
  let S:=softObservationGraph (closure G) L a
  have sc:IsClosed S:=softObservationGraph_closed isClosed_closure L a
  change (∃t:ℝ,(u,t)∈closure S) ↔ ∃t:ℝ,(u,t)∈closure G
  rw [sc.closure_eq]
  constructor
  · rintro ⟨t,mt⟩
    exact ⟨t-a*‖L u‖^2,mt⟩
  · rintro ⟨t,mt⟩
    refine ⟨t+a*‖L u‖^2,?_⟩
    change (u,t+a*‖L u‖^2-a*‖L u‖^2)∈closure G
    rwa [add_sub_cancel_right]

theorem soft_exact_energy (h:QuadraticCore G) (L:H→L[ℝ] J) (a:ℝ) (an:0≤a) {u:H} (hu:u∈h.domain) :
    closedEnergy (closure (softObservationGraph (closure G) L a)) u =
      closedEnergy (closure G) u+a*‖L u‖^2 := by
  let k:=softObservationCore h.closed L a an
  let S:=softObservationGraph (closure G) L a
  have sc:IsClosed S:=softObservationGraph_closed isClosed_closure L a
  have uk:u∈k.domain:=(soft_domain_read h L a an u).2 hu
  have lo (x:H)(t:ℝ)(ht:(x,t)∈closure G):closedEnergy (closure G) x≤t :=
    csInf_le ⟨0,fun _ hz=>h.closed.pos _ hz⟩ ht
  have ls (x:H)(t:ℝ)(ht:(x,t)∈closure S):closedEnergy (closure S) x≤t :=
    csInf_le ⟨0,fun _ hz=>k.closed.pos _ hz⟩ ht
  change closedEnergy (closure S) u=_
  apply le_antisymm
  · apply ls
    rw [sc.closure_eq]
    change (u,closedEnergy (closure G) u+a*‖L u‖^2-a*‖L u‖^2)∈closure G
    rw [add_sub_cancel_right]
    exact h.attained ⟨u,hu⟩
  · have m:(u,closedEnergy (closure S) u)∈closure S:=k.attained ⟨u,uk⟩
    rw [sc.closure_eq] at m ⊢
    change (u,closedEnergy S u-a*‖L u‖^2)∈closure G at m
    linarith only [lo u _ m]

theorem soft_exact_polar (h:QuadraticCore G) (L:H→L[ℝ] J) (a:ℝ) (an:0≤a)
    {u v:H} (hu:u∈h.domain) (hv:v∈h.domain) :
    ambientPolar (closure (softObservationGraph (closure G) L a)) u v =
      ambientPolar (closure G) u v+a*⟪L u,L v⟫ := by
  unfold ambientPolar
  rw [soft_exact_energy h L a an (h.domain.add_mem hu hv),
      soft_exact_energy h L a an (h.domain.sub_mem hu hv),map_add,map_sub,norm_add_sq_real,norm_sub_sq_real]
  ring

theorem true_soft_weak_read (h:QuadraticCore G) (L:H→L[ℝ] J) (a:ℝ) (an:0≤a)
    (R:ActualShiftedResolvent (softObservationCore h.closed L a an).effectiveEnergy)
    (f:H) {v:H} (hv:v∈h.domain) :
    ⟪R.R f,v⟫ + ambientPolar (closure G) (R.R f) v + a*⟪L (R.R f),L v⟫=⟪f,v⟫ := by
  have inside: R.R f∈h.domain := (soft_domain_read h L a an _).1 (R.range_mem f)
  have w:=R.weak f ⟨v,(soft_domain_read h L a an _).2 hv⟩
  change ⟪R.R f,v⟫+ambientPolar (closure (softObservationGraph (closure G) L a)) (R.R f) v=⟪f,v⟫ at w
  rw [soft_exact_polar h L a an inside hv] at w
  linarith only [w]

#print axioms soft_domain_read
#print axioms soft_exact_energy
#print axioms soft_exact_polar
#print axioms true_soft_weak_read
end KiwiLean.S0003
