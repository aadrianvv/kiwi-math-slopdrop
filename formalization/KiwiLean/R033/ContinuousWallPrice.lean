import KiwiLean.R033.SymmetricWallPrice
/-! Passage to the manuscript's genuine continuous tests. For any observation
set in the cutoff and any continuous nonnegative barrier, an additional
wall D exp(-η|t-s|) has polynomial price uniformly in time and window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal Topology
theorem continuous_kac_wall_price {η:ℝ} (hη:0<η) : ∃ K A:ℝ,0≤K ∧ 0<A ∧
  ∀ {a b:ℝ},0<a→2*a≤b→∀(Q:PathLaw (windowKernel a b)) (S:Set ℝ),S.Nonempty→
    ∀(k:ℝ→ℝ),Continuous k→∀(s:ℝ) {D:ℝ},0≤D→(∀x∈S,a≤exp x ∧ exp x≤b)→(∀x∈S,0≤k x)→
    Q.μ.real (below Q.X S (fun t=>k t+D*exp (-η*|t-s|))) ≤
      (A*(1+D)^K) * Q.μ.real (below Q.X S k) :=by
  obtain ⟨K,A,k0,a0,M⟩:=symmetric_kac_wall_price hη
  refine ⟨K,A,k0,a0,?_⟩
  intro a b ha hab Q S ne k ck s D hD band hk
  let := ne.to_subtype
  obtain ⟨z,hz⟩:=TopologicalSpace.exists_dense_seq (↥S)
  let t:=fun i:ℕ=>(z i:ℝ)
  let f:=fun x:ℝ=>k x+D*exp (-η*|x-s|)
  have C:Continuous f:=by dsimp only [f];fun_prop
  have E (d:ℝ→ℝ) (hd:Continuous d):below Q.X S d={w|∀i,Q.X (t i) w≤d (t i)}:=by
    ext w
    constructor
    · exact fun g i=>g _ (z i).2
    · intro h x hx
      exact hz.induction_on (p:=fun v=>Q.X v w≤d v) ⟨x,hx⟩
        (isClosed_le ((Q.cont w).comp continuous_subtype_val) (hd.comp continuous_subtype_val)) h
  change Q.μ.real (below Q.X S f) ≤ _
  rw [E f C,E k ck]
  exact M ha hab Q t (k∘t) s hD (fun i=>band _ (z i).2) (fun i=>hk _ (z i).2)
#print axioms continuous_kac_wall_price
end KiwiLean.R033
