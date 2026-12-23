import KiwiLean.S0012.PhysicalSegment
import KiwiLean.S0012.BoundarySegments
import KiwiLean.S0012.StageReachability

/-! The genuine boundary event consisting of rays completing k selected
stages. Its measure is a disjoint sum of products of true cone mass and
actual conditional continuation. Quantitative comparison with the
unbiased stopped kernel respects all shortest-route ties. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

namespace Schedule
variable (s : Schedule)

def stageRays (J : ℕ→ℕ) : ℕ→ℕ→Tree→Set BoundaryRay
  | 0,_,_=>Set.univ
  | k+1,n,T=>⋃ (v : Address) (_ : s.stageKernel J n v T≠0),afterCone v (stageRays J k (n+1) (below T v))

theorem measurableSet_stageRays (J : ℕ→ℕ) (k n : ℕ) (T : Tree) : MeasurableSet (s.stageRays J k n T) := by
  induction k generalizing n T with
  | zero=>exact MeasurableSet.univ
  | succ k ih=>exact MeasurableSet.iUnion (fun v=>MeasurableSet.iUnion (fun _=>measurable_afterCone v (ih (n+1) (below T v))))

theorem stageRays_anti (J : ℕ→ℕ) (k n : ℕ) (T : Tree) : s.stageRays J (k+1) n T ⊆ s.stageRays J k n T := by
  induction k generalizing n T with
  | zero=>exact subset_univ _
  | succ k ih=>
    intro x hx
    obtain ⟨v,hv,ha,hcone⟩:=mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨v,hv,ih (n+1) (below T v) ha,hcone⟩

theorem true_stageRays_mass (J : ℕ→ℕ) (k n : ℕ) (T : Tree) :
    s.actualFlow T (s.stageRays J (k+1) n T)=
    ∑' v : Address,if s.stageKernel J n v T≠0 then s.actualFlow T (addressCone v)*
      s.actualFlow (below T v) (s.stageRays J k (n+1) (below T v)) else 0 := by
  let E (v : Address) := if s.stageKernel J n v T≠0 then afterCone v (s.stageRays J k (n+1) (below T v)) else ∅
  have eY (v : Address) (h : s.stageKernel J n v T≠0) :
      E v=afterCone v (s.stageRays J k (n+1) (below T v)) := ite_eq_left h
  have eN (v : Address) (h : ¬s.stageKernel J n v T≠0) : E v=∅ := ite_eq_right h
  have he : s.stageRays J (k+1) n T=⋃v : Address,E v := by
    ext x;constructor
    · intro hx
      obtain ⟨v,hv,hx⟩:=mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨v,by rw [eY v hv];exact hx⟩
    · intro hx
      obtain ⟨v,hv⟩:=mem_iUnion.mp hx
      by_cases h : s.stageKernel J n v T≠0
      · rw [eY v h] at hv;exact mem_iUnion₂.mpr ⟨v,h,hv⟩
      · rw [eN v h] at hv;exact False.elim hv
  have hm (v : Address) : MeasurableSet (E v) := by
    by_cases h : s.stageKernel J n v T≠0
    · rw [eY v h];exact measurable_afterCone v (s.measurableSet_stageRays J k (n+1) _)
    · rw [eN v h];exact MeasurableSet.empty
  have hd : Pairwise (fun i j=>Disjoint (E i) (E j)) := by
    intro i j hij
    by_cases hi:s.stageKernel J n i T≠0
    · by_cases hj:s.stageKernel J n j T≠0
      · rw [eY i hi,eY j hj]
        exact (s.stage_disjoint J n T hi hj hij).mono inter_subset_right inter_subset_right
      · rw [eN j hj];exact disjoint_bot_right
    · rw [eN i hi];exact disjoint_bot_left
  rw [he,measure_iUnion hd hm];apply tsum_congr;intro v
  by_cases hv : s.stageKernel J n v T≠0
  · rw [eY v hv,ite_eq_left hv]
    exact consistent_afterCone s.actualFlow T v (s.measurableSet_stageRays J k (n+1) _) (fun _ hB=>s.actualFlow_consistent T v hB)
  · rw [eN v hv,measure_empty,ite_eq_right hv]

end Schedule

def keepingProduct (k n : ℕ) : ℝ≥0∞ := ∏ i∈Finset.range k,stageKeep (n+i)

theorem keepingProduct_succ (k n : ℕ) : keepingProduct (k+1) n=stageKeep n*keepingProduct k (n+1) := by
  rw [keepingProduct,Finset.prod_range_succ'];simp only [Nat.add_zero,Nat.add_succ,Nat.succ_add,keepingProduct,mul_comm]

theorem genuine_stage_survival_lower {s : ℕ} {T : Tree} (hT : T∈everyBallClean s) (J : ℕ→ℕ)
    (hJ : ∀ n,s≤n→0<J n) (k n : ℕ) (hn : s≤n) (u : Address) (hL : Legal T u) (hu : u.length≤(n+2)^3) :
    keepingProduct k n*polynomialSchedule.finiteStageMass J k n (below T u) ≤
      polynomialSchedule.actualFlow (below T u) (polynomialSchedule.stageRays J k n (below T u)) := by
  induction k generalizing n u with
  | zero=>simp [keepingProduct,Schedule.finiteStageMass,Schedule.stageRays]
  | succ k ih=>
    let S:=polynomialSchedule;let U:=below T u
    rw [polynomialSchedule.true_stageRays_mass,Schedule.finiteStageMass,keepingProduct_succ,←ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum;intro v
    by_cases hv : S.stageKernel J n v U≠0
    · rw [ite_eq_left hv]
      have h := stage_star_realized hn hT u hL hu J (hJ n hn) hv
      obtain ⟨i,w,_,_,_,_,hl,_,_,_⟩:=S.stageKernel_shape J n hv
      have hh := ih (n+1) (by omega) (u++v) ((legal_append _ _ _).mpr ⟨hL,hl⟩) h.2.2
      have h2 : keepingProduct k (n+1)*S.finiteStageMass J k (n+1) (below U v)≤
          S.actualFlow (below U v) (S.stageRays J k (n+1) (below U v)) := by simpa only [U,below_below] using hh
      calc
        _ = (stageKeep n*S.stageKernel J n v U)*(keepingProduct k (n+1)*S.finiteStageMass J k (n+1) (below U v)) := by ac_rfl
        _ ≤ _ := mul_le_mul' h.1 h2
    · have h0 : polynomialSchedule.stageKernel J n v (below T u)=0 := not_ne_iff.mp hv
      simp [h0]

#print axioms Schedule.true_stageRays_mass
#print axioms genuine_stage_survival_lower
end
end KiwiLean.S0012
