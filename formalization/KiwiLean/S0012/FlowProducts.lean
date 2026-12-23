import KiwiLean.S0012.Generation
import KiwiLean.S0012.AffinityTV
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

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
  | nil => simp [shifted]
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
