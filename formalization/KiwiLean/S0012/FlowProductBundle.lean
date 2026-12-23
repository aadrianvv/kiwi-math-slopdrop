import KiwiLean.S0012.AffinityTV
import KiwiLean.S0012.Generation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Compact proof unit; grouping only shared imports, no assumptions weakened. -/

/-! Multiplicative flow products on literal finite legal Ulam paths.
This deterministic module does not presume stationarity of either flow. -/
namespace KiwiLean.S0012
open scoped Classical BigOperators
noncomputable section

abbrev SplitRule := Address → ℕ → ℝ

def shifted (p : SplitRule) (i : ℕ) : SplitRule := fun v j => p (i::v) j

def pathMass (p : SplitRule) : Address → ℝ
  | [] => 1
  | i::v => p [] i * pathMass (shifted p i) v

@[simp] theorem pathMass_nil (p : SplitRule) : pathMass p [] = 1 := rfl
@[simp] theorem pathMass_cons (p : SplitRule) (i : ℕ) (v : Address) :
    pathMass p (i::v)=p [] i*pathMass (shifted p i) v := rfl

theorem pathMass_append_one (p : SplitRule) (v : Address) (i : ℕ) :
    pathMass p (v++[i])=pathMass p v*p v i := by
  induction v generalizing p with
  | nil => simp
  | cons j v ih => simp [ih,shifted,mul_assoc]

theorem pathMass_nonneg (p : SplitRule) (hp : ∀ v i,0≤p v i) (v : Address) : 0≤pathMass p v := by
  induction v generalizing p with
  | nil => simp
  | cons i v ih => exact mul_nonneg (hp [] i) (ih (shifted p i) fun u j => hp (i::u) j)

theorem pathMass_mul (p q : SplitRule) (v : Address) :
    pathMass (fun u i => p u i*q u i) v = pathMass p v*pathMass q v := by
  induction v generalizing p q with
  | nil => simp
  | cons i v ih =>
    change p [] i*q [] i*pathMass (fun u j => shifted p i u j*shifted q i u j) v= _
    rw [ih,pathMass_cons,pathMass_cons]
    ring

theorem pathMass_affinity (p q : SplitRule) (hp : ∀ v i,0≤p v i) (hq : ∀ v i,0≤q v i) (v : Address) :
    pathMass (fun u i => Real.sqrt (p u i*q u i)) v = Real.sqrt (pathMass p v*pathMass q v) := by
  induction v generalizing p q with
  | nil => simp
  | cons i v ih =>
    change Real.sqrt (p [] i*q [] i)*pathMass (fun u j => Real.sqrt (shifted p i u j*shifted q i u j)) v = _
    rw [ih (shifted p i) (shifted q i) (fun u j => hp (i::u) j) (fun u j => hq (i::u) j),pathMass_cons,pathMass_cons]
    rw [← Real.sqrt_mul (mul_nonneg (hp [] i) (hq [] i))]
    congr 1; ring

/-- For nonnegative subprobability splits, total depth mass is at most 1.
The sum uses the exact legal finite generation, not all addresses. -/
theorem pathMass_sum_le_one (T : Tree) (p : SplitRule) (hp : ∀ v i,0≤p v i)
    (hs : ∀ v, ∑ i∈Finset.range (T v), p v i≤1) (n : ℕ) :
    ∑ v∈level T n,pathMass p v≤1 := by
  induction n generalizing T p with
  | zero => simp [level]
  | succ n ih =>
    rw [level_succ_root,Finset.sum_biUnion]
    · calc
        _ = ∑ i∈Finset.range (T []), p [] i*∑ v∈level (below T [i]) n,pathMass (shifted p i) v := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_image (fun _ _ _ _ h => List.cons.inj h |>.2),Finset.mul_sum]
          simp only [pathMass_cons]
        _ ≤ ∑ i∈Finset.range (T []),p [] i := by
          apply Finset.sum_le_sum
          intro i _
          have H := ih (below T [i]) (shifted p i) (fun u j => hp (i::u) j) (fun u => hs (i::u))
          simpa using mul_le_mul_of_nonneg_left H (hp [] i)
        _ ≤ 1 := hs []
    · intro i _ j _ hne
      apply Finset.disjoint_left.mpr
      intro v hi hj
      obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hi
      obtain ⟨b,_,hb⟩:=Finset.mem_image.mp hj
      exact hne (List.cons.inj (ha.trans hb.symm)).1

/-- The actual number of marked nonterminal vertices of a path. -/
def defectCount (D : Address→Prop) : Address→ℕ
  | [] => 0
  | i::v => (if D [] then 1 else 0)+defectCount (fun u => D (i::u)) v

theorem pathMass_defect_bound (S : Address→ℝ) (D : Address→Prop) (ρ : ℝ)
    (hρ : 0≤ρ) (hS : ∀ v,0≤S v ∧ S v≤1) (hD : ∀ v,D v→S v≤ρ) (v : Address) :
    pathMass (fun u _ => S u) v ≤ ρ^(defectCount D v) := by
  induction v generalizing S D with
  | nil => simp [defectCount]
  | cons i v ih =>
    change S []*pathMass (fun u _ => S (i::u)) v≤ρ^((if D [] then 1 else 0)+defectCount (fun u=>D (i::u)) v)
    have I := ih (fun u => S (i::u)) (fun u => D (i::u)) (fun u => hS _) (fun u => hD _)
    rw [pow_add]
    apply mul_le_mul _ I (pathMass_nonneg _ (fun u _ => (hS (i::u)).1) _) (by positivity)
    by_cases h : D []
    · simpa [h] using hD [] h
    · simpa [h] using (hS []).2

#print axioms pathMass_affinity
#print axioms pathMass_sum_le_one
#print axioms pathMass_defect_bound
end
end KiwiLean.S0012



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
      (mul_le_of_le_one_left (Finset.sum_nonneg fun i _ => hu v i) (hms v)).trans (hus v)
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

