import KiwiLean.R033.PathLaw
import KiwiLean.P4b.BarrierLimit
import KiwiLean.R033.OrthantColumn
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem sech_high_barrier (L:PathLaw stationary) (T:ℝ):
    ∃n:ℕ,0 < L.μ.real (below L.X (Icc 0 T) (fun _=>(n:ℝ))):=by
  let s:=fun n:ℕ=>below L.X (Icc 0 T) (fun _=>(n:ℝ))
  have all:(⋃n,s n)=univ:=by
    apply Set.eq_univ_of_forall;intro ω
    obtain ⟨z,hz⟩:=isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) T) (L.cont ω).continuousOn
    obtain ⟨n,hn⟩:=exists_nat_gt z
    exact mem_iUnion.mpr ⟨n,fun t ht=>(hz (mem_image_of_mem _ ht)).trans hn.le⟩
  have un:L.μ (⋃n,s n)≠0:=by rw [all,measure_univ];norm_num
  obtain ⟨n,hn⟩:=exists_measure_pos_of_not_measure_iUnion_null un
  exact ⟨n,ENNReal.toReal_pos hn.ne' (measure_ne_top _ _)⟩

#print axioms orthant_column_cost
#print axioms sech_high_barrier
end KiwiLean.R033
