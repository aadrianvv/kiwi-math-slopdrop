import KiwiLean.S0012.SpinePathSum
import KiwiLean.S0012.SpineARFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.List.GetD

/-! Literal finite reverse W trajectory and its actual side-forest inputs,
constructed by append at each successive parent. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

def reverseWeights (w : Tree→ℝ) (T : Tree) : Address→List ℝ
  | [] => [w T]
  | i::v => reverseWeights w (below T [i]) v ++ [w T]

def reverseInputs (w : Tree→ℝ) (m : ℝ) (T : Tree) : Address→List ℝ
  | [] => [w T]
  | i::v => reverseInputs w m (below T [i]) v ++ [sideWeight w (T []) i (forest [] T)/m]

@[simp] theorem reverseWeights_length (w : Tree→ℝ) (T : Tree) (v : Address) :
    (reverseWeights w T v).length=v.length+1 := by
  induction v generalizing T with
  | nil => simp [reverseWeights]
  | cons i v ih => simp [reverseWeights,ih]

@[simp] theorem reverseInputs_length (w : Tree→ℝ) (m : ℝ) (T : Tree) (v : Address) :
    (reverseInputs w m T v).length=v.length+1 := by
  induction v generalizing T with
  | nil => simp [reverseInputs]
  | cons i v ih => simp [reverseInputs,ih]

theorem reverseWeights_last (w : Tree→ℝ) (T : Tree) (v : Address) :
    (reverseWeights w T v).getD v.length 0=w T := by
  cases v with
  | nil => simp [reverseWeights]
  | cons i v =>
    rw [reverseWeights,List.getD_append_right _ _ _ _ (by simp)]
    simp

theorem reverseWeights_zero (w : Tree→ℝ) (T : Tree) (v : Address) :
    (reverseWeights w T v).getD 0 0=w (below T v) := by
  induction v generalizing T with
  | nil => simp [reverseWeights]
  | cons i v ih =>
    rw [reverseWeights,List.getD_append _ _ _ _ (by simp)]
    rw [ih,below_below]; rfl

theorem reverseInputs_zero (w : Tree→ℝ) (m : ℝ) (T : Tree) (v : Address) :
    (reverseInputs w m T v).getD 0 0=w (below T v) := by
  induction v generalizing T with
  | nil => simp [reverseInputs]
  | cons i v ih =>
    rw [reverseInputs,List.getD_append _ _ _ _ (by simp)]
    rw [ih,below_below]; rfl

theorem sideWeight_eq_erase (w : Tree→ℝ) (k i : ℕ) (X : ℕ→Tree) :
    sideWeight w k i X=∑ j∈(Finset.range k).erase i,w (X j) := by
  unfold sideWeight
  rw [Finset.univ_eq_attach]
  exact Finset.sum_attach _ (fun j : ℕ => w (X j))

theorem reverseTrajectory_rec (w : Tree→ℝ) (m : ℝ) (hm : 0<m) (T : Tree)
    (hSmooth : ∀ u,Legal T u→m*w (below T u)=
      ∑ i∈Finset.range (T u),w (below T (u++[i])))
    (v : Address) (hv : Legal T v) :
    ∀ j < v.length,(reverseWeights w T v).getD (j+1) 0 =
      (reverseWeights w T v).getD j 0 / m+(reverseInputs w m T v).getD (j+1) 0 := by
  induction v generalizing T with
  | nil => simp
  | cons i v ih =>
    intro j hj
    have hl := (legal_cons T i v).mp hv
    let U := below T [i]
    have hU (u : Address) (hu : Legal U u) :
        m*w (below U u)=∑ j∈Finset.range (U u),w (below U (u++[j])) := by
      have hh := hSmooth ([i]++u) ((legal_append T [i] u).mpr
        ⟨(legal_cons T i []).mpr ⟨hl.1,trivial⟩,hu⟩)
      simpa only [U,below_below,below,List.append_assoc] using hh
    by_cases hjv : j<v.length
    · have h1 : j+1 < (reverseWeights w U v).length := by simp; omega
      have h2 : j < (reverseWeights w U v).length := by simp; omega
      have h3 : j+1 < (reverseInputs w m U v).length := by simp; omega
      change ((reverseWeights w U v)++[w T]).getD (j+1) 0 =
        ((reverseWeights w U v)++[w T]).getD j 0/m+
          ((reverseInputs w m U v)++[sideWeight w (T []) i (forest [] T)/m]).getD (j+1) 0
      rw [List.getD_append _ _ _ _ h1,List.getD_append _ _ _ _ h2,List.getD_append _ _ _ _ h3]
      exact ih U hU hl.2 j hjv
    · have e : j=v.length := by simp at hj; omega
      subst j
      change ((reverseWeights w U v)++[w T]).getD (v.length+1) 0 =
        ((reverseWeights w U v)++[w T]).getD v.length 0/m+
          ((reverseInputs w m U v)++[sideWeight w (T []) i (forest [] T)/m]).getD (v.length+1) 0
      rw [List.getD_append_right _ _ _ _ (by simp),List.getD_append _ _ _ _ (by simp),
        List.getD_append_right _ _ _ _ (by simp)]
      simp only [reverseWeights_length,reverseInputs_length,Nat.sub_self, reverseWeights_last]
      simp [List.getD_eq_getElem?_getD]
      have hroot := hSmooth [] (legal_nil T)
      simp only [below_nil,List.nil_append] at hroot
      have hi : i∈Finset.range (T []) := Finset.mem_range.mpr hl.1
      have E := Finset.add_sum_erase (Finset.range (T [])) (fun k=>w (below T [k])) hi
      have hSide : sideWeight w (T []) i (forest [] T)=∑ j∈(Finset.range (T [])).erase i,w (below T [j]) := by
        rw [sideWeight_eq_erase]
        rfl
      rw [hSide]
      change w T=w (below T [i])/m+_
      rw [←add_div,E,←hroot]
      field_simp [hm.ne']

#print axioms reverseTrajectory_rec
end
end KiwiLean.S0012
