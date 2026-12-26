import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Topology.Order.IntermediateValue

/-! Slicing open convex sets by a finite affine hyperplane
arrangement. Regularity only concerns systems with a solution. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {α V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def flag (p : Prop) : ℝ := by classical exact if p then 1 else 0

lemma flag_true {p : Prop} (h : p) : flag p = 1 := by simp [flag,h]
lemma flag_false {p : Prop} (h : ¬p) : flag p = 0 := by simp [flag,h]
lemma flag_nonneg (p : Prop) : 0 ≤ flag p := by unfold flag;split <;> norm_num
lemma flag_le (p : Prop) : flag p ≤ 1 := by unfold flag;split <;> norm_num

def level (F : α → V →L[ℝ] ℝ) (a : α → ℝ) (s : Finset α) :=
  {x | ∀ i ∈ s, F i x = a i}

def Regular (F : α → V →L[ℝ] ℝ) (a : α → ℝ) :=
  ∀ s : Finset α, (level F a s).Nonempty → ∀ b : α → ℝ, (level F b s).Nonempty

variable (F : α → V →L[ℝ] ℝ) (a : α → ℝ)

lemma convex_level (s : Finset α) : Convex ℝ (level F a s) := by
  intro x hx y hy u v _ _ e i hi
  rw [map_add,map_smul,map_smul,hx i hi,hy i hi,←add_smul,e,one_smul]

variable [DecidableEq α]

def side (i : α) (t : Finset α) : Set V :=
  if i ∈ t then {x | a i < F i x} else {x | F i x < a i}

def chamber (s t : Finset α) := ⋂ i ∈ s, side F a i t

lemma chamber_open (s t : Finset α) : IsOpen (chamber F a s t) := by
  apply isOpen_biInter_finset
  intro i _
  unfold side
  split
  · exact isOpen_lt continuous_const (F i).continuous
  exact isOpen_lt (F i).continuous continuous_const

lemma chamber_convex (s t : Finset α) : Convex ℝ (chamber F a s t) := by
  apply convex_iInter₂
  intro i _
  unfold side
  split
  · exact convex_halfSpace_gt (F i).toLinearMap.isLinear _
  exact convex_halfSpace_lt (F i).toLinearMap.isLinear _

lemma perturb {W : Set V} (o : IsOpen W) {x : V} (p : x ∈ W) (v : V) :
    ∃ t : ℝ, 0 < t ∧ x+t • v ∈ W ∧ x+(-t) • v ∈ W := by
  have C : Continuous (fun t : ℝ => x+t • v) := by fun_prop
  have D : Continuous (fun t : ℝ => x+(-t) • v) := by fun_prop
  have H := (o.preimage C).mem_nhds (x := 0) (by simp [p])
  have K := (o.preimage D).mem_nhds (x := 0) (by simp [p])
  have T : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  have E : ∀ᶠ t : ℝ in 𝓝[>] 0, x+t • v ∈ W ∧ x+(-t) • v ∈ W :=
    mem_nhdsWithin_of_mem_nhds (inter_mem H K)
  exact (T.and E).exists

lemma crosses {s : Finset α} {i : α} (e : i ∉ s) (h : Regular F a)
    {W : Set V} (o : IsOpen W)
    (b : (W ∩ level F a (insert i s)).Nonempty) :
    ((W ∩ level F a s) ∩ {x | F i x < a i}).Nonempty ∧
    ((W ∩ level F a s) ∩ {x | a i < F i x}).Nonempty := by
  obtain ⟨x,hx,g⟩ := b
  obtain ⟨v,hv⟩ := h (insert i s) ⟨x,g⟩ (fun j => if j = i then 1 else 0)
  have L : F i v = 1 := by simpa using hv i (Finset.mem_insert_self _ _)
  have A : F i x = a i := g i (Finset.mem_insert_self _ _)
  have Q (t : ℝ) : x+t • v ∈ level F a s := by
    intro j hj
    have d : j ≠ i := by rintro rfl;exact e hj
    have Y := Finset.mem_insert_of_mem hj (b := i)
    simp [map_add,map_smul,hv j Y,g j Y,d]
  obtain ⟨t,p,u,w⟩ := perturb o hx v
  refine ⟨⟨_,⟨w,Q (-t)⟩,?_⟩,⟨_,⟨u,Q t⟩,?_⟩⟩ <;> simp [map_add,map_smul,L,A,p]

end Arrangement
end KiwiLean.S0003
