import KiwiLean.R404.Dec23GPSHereditaryMetric

/-! Continuity of a parameter-dependent order-preserving change of chart
on the compact crossing-state space. Neither continuity of fixed
crossing *indicators* nor any boundary-zero assumption is needed. -/
noncomputable section
open Real Set Filter TopologicalSpace
open scoped Topology
namespace KiwiLean.R404.GPSHereditary
variable {X P : Type*} [TopologicalSpace X] [TopologicalSpace P] {r : X → X → Prop}

theorem isOpen_joint_miss [Approximating r] : IsOpen {z : X × State r | z.1 ∉ z.2.crossed} := by
  apply isOpen_prod_iff.mpr
  intro x s no
  obtain ⟨y,_,rel,missed⟩ := dense_miss_predecessor dense_univ no
  exact ⟨{z | r y z},miss y,OpenUpper.above_open y,isOpen_miss _,rel,missed,
    fun z hz hit => hz.2 (z.2.lower hz.1 hit)⟩

def push (h : X ≃ₜ X) (rel : ∀ {x y}, r x y → r (h.symm x) (h.symm y)) (s : State r) : State r where
  crossed := h.symm ⁻¹' s.crossed
  closed := s.closed.preimage h.symm.continuous
  lower := fun hxy hy => s.lower (rel hxy) hy

theorem continuous_push [Approximating r] (h : P → X ≃ₜ X)
    (toC : Continuous (fun z : P × X => h z.1 z.2)) (invC : Continuous (fun z : P × X => (h z.1).symm z.2))
    (rel : ∀ p {x y}, r x y → r ((h p).symm x) ((h p).symm y)) :
    Continuous (fun z : P × State r => push (h z.1) (rel z.1) z.2) := by
  apply continuous_generateFrom_iff.mpr
  rintro U (⟨x,rfl⟩|⟨O,op,rfl⟩)
  · exact isOpen_joint_miss.preimage ((invC.comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)
  · apply isOpen_prod_iff.mpr
    rintro p s ⟨q,qO,hit⟩
    have mem : (p,(h p).symm q) ∈ (fun z : P × X => h z.1 z.2) ⁻¹' O := by simpa using qO
    obtain ⟨A,B,aO,bO,ap,bx,sub⟩ := isOpen_prod_iff.mp (op.preimage toC) p _ mem
    refine ⟨A,GPSHereditary.hit B,aO,isOpen_hit bO,ap,⟨(h p).symm q,bx,hit⟩,?_⟩
    rintro ⟨v,k⟩ ⟨va,y,yB,yes⟩
    exact ⟨h v y,@sub (v,y) ⟨va,yB⟩,by change (h v).symm (h v y) ∈ k.crossed; rwa [(h v).symm_apply_apply]⟩

#print axioms isOpen_joint_miss
#print axioms continuous_push
end KiwiLean.R404.GPSHereditary
