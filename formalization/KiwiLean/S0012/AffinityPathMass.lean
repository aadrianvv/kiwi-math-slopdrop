import KiwiLean.S0012.FlowProducts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! From separated local probability splits to exponential global
Hellinger affinity, with an explicit low-defect exceptional path term. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

/-- Agreement on every legal child suffices on an actual legal path. -/
theorem pathMass_congr_legal (T : Tree) (p q : SplitRule)
    (h : ∀ v i, i<T v→p v i=q v i) (v : Address) (hv : Legal T v) : pathMass p v=pathMass q v := by
  induction v generalizing T p q with
  | nil => simp
  | cons i v ih =>
    rw [pathMass_cons,pathMass_cons,h [] i hv.1]
    rw [ih (below T [i]) (shifted p i) (shifted q i) (fun u j hu => h (i::u) j hu) hv.2]

def localAffinity (T : Tree) (m u : SplitRule) (v : Address) : ℝ :=
  hellinger (Finset.range (T v)) (m v) (u v)

def normalizedAffinity (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) : ℝ :=
  if 0<localAffinity T m u v then Real.sqrt (m v i*u v i)/localAffinity T m u v else 0

private theorem normalized_nonneg (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) :
    0≤normalizedAffinity T m u v i := by unfold normalizedAffinity; split <;> positivity

private theorem normalized_sum_le (T : Tree) (m u : SplitRule) (v : Address) :
    ∑ i∈Finset.range (T v), normalizedAffinity T m u v i≤1 := by
  by_cases h : 0<localAffinity T m u v
  · simp only [normalizedAffinity,h,ite_true,← Finset.sum_div]
    change localAffinity T m u v/localAffinity T m u v≤1
    rw [div_self h.ne']
  · simp [normalizedAffinity,h]

private theorem normalized_exact (T : Tree) (m u : SplitRule) (v : Address) (i : ℕ) (hi : i<T v) :
    Real.sqrt (m v i*u v i) = normalizedAffinity T m u v i * localAffinity T m u v := by
  by_cases h : 0<localAffinity T m u v
  · simp only [normalizedAffinity,h,ite_true]; field_simp
  · have H : Real.sqrt (m v i*u v i)≤localAffinity T m u v := Finset.single_le_sum (f:=fun i => Real.sqrt (m v i*u v i))
      (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_range.mpr hi)
    have hz : Real.sqrt (m v i*u v i)=0 := le_antisymm (H.trans (le_of_not_gt h)) (Real.sqrt_nonneg _)
    simp [normalizedAffinity,h,hz]

/-- Actual depth affinity is bounded by the exponential in the required
number of local defects plus the square root of the low-defect reference
mass. This is the deterministic decomposition used after the reverse-spine
avoidance estimate. -/
theorem path_affinity_defect_bound (T : Tree) (m u : SplitRule)
    (hm : ∀ v i,0≤m v i) (hu : ∀ v i,0≤u v i)
    (hms : ∀ v,∑ i∈Finset.range (T v),m v i≤1) (hus : ∀ v,∑ i∈Finset.range (T v),u v i≤1)
    (D : Address→Prop) (ρ : ℝ) (hρ : 0≤ρ) (hr : ρ≤1)
    (hdefect : ∀ v,D v→localAffinity T m u v≤ρ) (n k : ℕ) :
    hellinger (level T n) (pathMass m) (pathMass u) ≤
      ρ^k+Real.sqrt (∑ v∈(level T n).filter (fun v => defectCount D v<k), pathMass u v) := by
  let S := localAffinity T m u
  let q := normalizedAffinity T m u
  let G := (level T n).filter fun v => k≤defectCount D v
  let B := (level T n).filter fun v => ¬k≤defectCount D v
  have hS (v : Address) : 0≤S v ∧ S v≤1 := by
    refine ⟨hellinger_nonneg _ _ _,?_⟩
    have H := hellinger_le_mass (Finset.range (T v)) (m v) (u v) (fun i _ => hm v i) (fun i _ => hu v i)
    have hmul : (∑ i∈Finset.range (T v),m v i)*(∑ i∈Finset.range (T v),u v i) ≤ 1 :=
      mul_le_one₀ (hms v) (Finset.sum_nonneg fun i _ => hu v i) (hus v)
    exact H.trans (by simpa using Real.sqrt_le_sqrt hmul)
  have exactPath (v : Address) (hv : Legal T v) :
      Real.sqrt (pathMass m v*pathMass u v)= pathMass q v*pathMass (fun w _ => S w) v := by
    rw [← pathMass_affinity m u hm hu,← pathMass_mul]
    exact pathMass_congr_legal T _ _ (normalized_exact T m u) v hv
  have hg (v : Address) (hv : v∈G) : Real.sqrt (pathMass m v*pathMass u v)≤ρ^k*pathMass q v := by
    have hl := (mem_level T n v).mp (Finset.mem_filter.mp hv).1
    rw [exactPath v hl.2,mul_comm (ρ^k) (pathMass q v)]
    apply mul_le_mul_of_nonneg_left _ (pathMass_nonneg q (normalized_nonneg T m u) v)
    have H := pathMass_defect_bound S D ρ hρ hS hdefect v
    refine H.trans ?_
    have hk : k≤defectCount D v := (Finset.mem_filter.mp hv).2
    calc
      ρ^(defectCount D v) = ρ^(k+(defectCount D v-k)) := by rw [Nat.add_sub_of_le hk]
      _ = ρ^k*ρ^(defectCount D v-k) := pow_add _ _ _
      _ ≤ ρ^k := mul_le_of_le_one_right (pow_nonneg hρ k) (pow_le_one₀ hρ hr)
  have gsum : hellinger G (pathMass m) (pathMass u)≤ρ^k := by
    unfold hellinger
    calc
      _ ≤ ∑ v∈G,ρ^k*pathMass q v := Finset.sum_le_sum hg
      _ = ρ^k*∑ v∈G,pathMass q v := (Finset.mul_sum _ _ _).symm
      _ ≤ ρ^k*∑ v∈level T n,pathMass q v := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hρ _)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => pathMass_nonneg q (normalized_nonneg T m u) v)
      _ ≤ ρ^k := by
        simpa using mul_le_mul_of_nonneg_left (pathMass_sum_le_one T q (normalized_nonneg T m u) (normalized_sum_le T m u) n) (pow_nonneg hρ k)
  have bsum : hellinger B (pathMass m) (pathMass u)≤Real.sqrt (∑ v∈B,pathMass u v) := by
    have H := hellinger_le_mass B (pathMass m) (pathMass u)
      (fun v _ => pathMass_nonneg m hm v) (fun v _ => pathMass_nonneg u hu v)
    apply H.trans; apply Real.sqrt_le_sqrt
    have hM : ∑ v∈B,pathMass m v≤1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun v _ _ => pathMass_nonneg m hm v)).trans (pathMass_sum_le_one T m hm hms n)
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun v _ => pathMass_nonneg u hu v) hM
  have es : hellinger (level T n) (pathMass m) (pathMass u)=hellinger G (pathMass m) (pathMass u)+hellinger B (pathMass m) (pathMass u) := by
    unfold hellinger G B
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [es]
  exact add_le_add gsum (by simpa [B,not_le] using bsum)

#print axioms path_affinity_defect_bound
end
end KiwiLean.S0012
