module

public import KiwiLean.R420.CircuitWallFeasibility
import Mathlib.Tactic.Linarith

/-! # The exposed face sets of a simple support polyhedron

Every feasible row's tight set extends to a dual vertex, without invoking
a polytope library or assuming a face list. Conversely every subset of
a simple vertex's independent tight set is exposed: make precisely its
unselected inequalities slack by interpolating one interior direction.
-/
public section
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {H : Submodule ℝ (V→ℝ)} {d : ℕ} {t : V→ℝ}
local notation "N" => Nodes H t

omit [DecidableEq V] in
theorem improve_tight (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (x : H) (cap : Feasible t x) (no : ¬Determines H (active t x)) :
    ∃ z : H, Feasible t z ∧ active t x⊂active t z := by
  classical
  unfold Determines at no
  push Not at no
  obtain ⟨a,b,eq,ne⟩ := no
  let u := a-b
  have vanish (j : V) (hj : j∈active t x) : u.val j=0 := sub_eq_zero.mpr (eq _ hj)
  have moving : ∃ j, 0<u.val j := by
    by_contra! h
    exact (sub_ne_zero.mpr ne) (center _ h)
  let P := Finset.univ.filter fun j => 0<u.val j
  have mem (j : V) : j∈P ↔ 0<u.val j := by simp [P]
  obtain ⟨q,hq⟩ := moving
  obtain ⟨k,kP,least⟩ := Finset.exists_min_image P (fun j => (t j-x.val j)/u.val j) ⟨q,(mem q).mpr hq⟩
  let h := (t k-x.val k)/u.val k
  have uk := (mem k).mp kP
  have notT : k∉active t x := fun e => uk.ne' (vanish _ e)
  have hpos : 0<h := div_pos (sub_pos.mpr (lt_of_le_of_ne (cap k) (fun e => notT (mem_active.mpr e)))) uk
  let y := x+h • u
  have eval (j : V) : y.val j=x.val j+h*u.val j := rfl
  have up : active t x ⊆ active t y := by
    intro j hj
    exact mem_active.mpr (by rw [eval,vanish j hj,mul_zero,add_zero,mem_active.mp hj])
  have new : k∈active t y := by
    apply mem_active.mpr
    rw [eval,show h*u.val k=t k-x.val k from div_mul_cancel₀ _ uk.ne']
    ring
  refine ⟨y,?_,(Finset.ssubset_iff_of_subset up).mpr ⟨k,new,notT⟩⟩
  intro j
  rw [eval]
  by_cases jp : 0<u.val j
  · have := (le_div_iff₀ jp).mp (least j ((mem j).mpr jp))
    linarith
  exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le (not_lt.mp jp))).trans (cap j)

omit [DecidableEq V] in
theorem extend_to_node (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (x : H) (cap : Feasible t x) : ∃ y : N, active t x⊆active t y.val := by
  classical
  let good (F : Finset V) := ∃ z : H, Feasible t z ∧ active t x⊆active t z ∧ F=active t z
  let E := Finset.univ.filter good
  have mem (F : Finset V) : F∈E ↔ good F := by simp [E]
  obtain ⟨F,hF,mx⟩ := Finset.exists_max_image E Finset.card ⟨active t x,(mem _).mpr ⟨x,cap,Finset.Subset.rfl,rfl⟩⟩
  obtain ⟨z,hz,sub,rfl⟩ := (mem F).mp hF
  have det : Determines H (active t z) := by
    by_contra no
    obtain ⟨z',cap',more⟩ := improve_tight center z hz no
    exact (Finset.card_lt_card more).not_ge (mx _ ((mem _).mpr ⟨z',cap',sub.trans more.subset,rfl⟩))
  exact ⟨⟨z,hz,det⟩,sub⟩

theorem expose_subset (R : RowFrame H d) (z : N) (size : (active t z.val).card=d)
    (S : Finset V) (sub : S⊆active t z.val) :
    ∃ x : H, Feasible t x ∧ active t x=S := by
  classical
  let F : Bases V d := ⟨active t z.val,size⟩
  let u := R.row F (fun j => if j∈S then 0 else -1)
  have coord (j : V) (jF : j∈F.val) : u.val j=if j∈S then 0 else -1 :=
    R.on_basis F _ j jF
  have small : ∀ᶠ s : ℝ in 𝓝 0, ∀ j ∉ F.val, z.val.val j+s*u.val j<t j := by
    apply eventually_all.mpr
    intro j
    by_cases inF : j∈F.val
    · exact .of_forall fun _ h => False.elim (h inF)
    have lt : z.val.val j<t j := lt_of_le_of_ne (z.property.1 _) (fun e => inF (mem_active.mpr e))
    have cont : Tendsto (fun s : ℝ => z.val.val j+s*u.val j) (𝓝 0) (𝓝 (z.val.val j)) := by
      simpa using (tendsto_const_nhds (x:=z.val.val j) (f:=𝓝 (0:ℝ))).add
        ((tendsto_id (x:=𝓝 (0:ℝ))).mul (tendsto_const_nhds (x:=u.val j)))
    filter_upwards [cont.eventually_lt_const lt] with s h using fun _ => h
  obtain ⟨s,ok,sp⟩ := ((small.filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have pos : 0<s := sp
  let x := z.val+s • u
  have eval (j : V) : x.val j=z.val.val j+s*u.val j := rfl
  have on (j : V) (jS : j∈S) : x.val j=t j := by
    rw [eval,coord _ (sub jS),ite_eq_left jS,mul_zero,add_zero,mem_active.mp (sub jS)]
  have off (j : V) (jS : j∉S) : x.val j<t j := by
    by_cases inF : j∈F.val
    · rw [eval,coord _ inF,ite_eq_right jS,mem_active.mp inF,mul_neg_one]
      linarith
    exact ok _ inF
  refine ⟨x,fun j => ?_,Finset.ext fun j => ?_⟩
  · by_cases jS : j∈S
    · exact (on j jS).le
    exact (off j jS).le
  rw [mem_active]
  exact ⟨fun e => by_contra fun jS => (off j jS).ne e,on j⟩

theorem face_rows_iff (R : RowFrame H d) (center : ∀ u : H, (∀ v, u.val v ≤ 0) → u=0)
    (simple : ∀ z : N, (active t z.val).card=d) (S : Finset V) :
    (∃ x : H, Feasible t x ∧ active t x=S) ↔ ∃ z : N, S⊆active t z.val := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact extend_to_node center x hx
  rintro ⟨z,sub⟩
  exact expose_subset R z (simple z) S sub

#print axioms face_rows_iff
end KiwiLean.R420.DualPivot
