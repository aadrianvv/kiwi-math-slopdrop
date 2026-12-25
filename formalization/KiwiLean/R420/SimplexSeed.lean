import KiwiLean.R420.InitialSimplex
import KiwiLean.R420.SimplexSupport
import KiwiLean.R420.CircuitArrangement
import KiwiLean.R420.Center
import KiwiLean.R420.CircuitActiveVariables

/-! A true initial physical simplex support constructed from the finite
angular row frame. Every feasible dual row is explicitly a convex
combination of its d+1 designated rows, so there are no other contacts. -/
noncomputable section
namespace KiwiLean.R420.Wall
open P26a.FaceRing P26a.FaceRing.Canonical Module Set
set_option autoImplicit false
universe w
variable {V : Type w} [Fintype V] [DecidableEq V] [Nonempty V] {d : ℕ} {θ : Fin d→V→ℝ}
local notation "H" => (Submodule.span ℝ (Set.range θ))

omit [Fintype V] [DecidableEq V] [Nonempty V] in
theorem ray_hull_centered (z : Centered θ) :
    ∀ L : Dual ℝ (Fin d→ℝ), (∀ v,0≤L (fun i=>θ i v)) →
      ∀ v, L (fun i=>θ i v)=0 := by
  intro L nonneg
  let b := Pi.basisFun ℝ (Fin d)
  let c (i : Fin d) := L (b i)
  have read : (fun v => L (fun i=>θ i v)) = ∑ i,c i • θ i := by
    ext v
    calc
      _ = L (∑ i, θ i v • b i) := by
        apply congrArg L
        exact (b.sum_repr (fun i=>θ i v)).symm
      _ = _ := by
        simp only [map_sum,map_smul,c,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
  have mem : (fun v => L (fun i=>θ i v)) ∈ H := by
    rw [read]
    exact Submodule.sum_mem _ (fun i _=>(H).smul_mem _ (Submodule.subset_span (mem_range_self i)))
  exact congrFun (z _ mem nonneg)

omit [Nonempty V] in
theorem row_frame_spark (R : DualPivot.RowFrame H d) (enough : d≤Fintype.card V) :
    ∀ (I : Type) [Fintype I] (v : I→V), Function.Injective v →
      Fintype.card I≤d → LinearIndependent ℝ ((fun j i=>θ i j) ∘ v) := by
  classical
  intro I _ v inj small
  rw [Fintype.linearIndependent_iff]
  intro c zero k
  let T : Finset V := Finset.univ.image v
  have tcard : T.card=Fintype.card I := by simp [T,Finset.card_image_of_injective _ inj]
  obtain ⟨F,sub,_,fc⟩ := Finset.exists_subsuperset_card_eq (n:=d) (Finset.subset_univ T)
    (by rw [tcard]; exact small) (by simpa using enough)
  let a := R.row ⟨F,fc⟩ (fun j=>if j=v k then 1 else 0)
  obtain ⟨x,xe⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp a.property
  have read (j : V) : a.val j = ∑ i,x i*θ i j := by
    rw [← xe,Finset.sum_apply]
    rfl
  have fit (l : I) : a.val (v l)=if l=k then 1 else 0 := by
    have e := R.on_basis ⟨F,fc⟩ (fun j=>if j=v k then 1 else 0) (v l)
      (sub (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩))
    change a.val (v l)=_ at e
    by_cases h : l=k
    · subst l; simpa using e
    · simpa only [ite_eq_right h,ite_eq_right (fun he=>h (inj he))] using e
  let L : (Fin d→ℝ)→ₗ[ℝ] ℝ := equation x
  have ev (l : I) : L (fun i=>θ i (v l))=a.val (v l) := by
    rw [read]
    change equation x (fun i=>θ i (v l))=_
    rw [equation_val]
    exact Finset.sum_congr rfl fun _ _=>mul_comm _ _
  have h := congrArg L zero
  simp only [map_zero,map_sum,map_smul,smul_eq_mul,Function.comp_apply,ev,fit, mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  exact h

theorem initial_physical_support (R : DualPivot.RowFrame H d) (dim : finrank ℝ H=d)
    (hd : 0<d) (z : Centered θ) (enough : d≤Fintype.card V) :
    ∃ s : V→ℝ, (∀ v,0<s v) ∧
      (∀ a : DualPivot.Nodes H s,(DualPivot.active s a.val).card=d) ∧
      ∃ A : Finset V, A.card=d+1 ∧
        (∀ v, v∈A ↔ DualPivot.Contact H s v) ∧
        (∀ v, DualPivot.Contact H s v → s v=1) := by
  classical
  let p (v : V) : Fin d→ℝ := fun i=>θ i v
  obtain ⟨I,hi,f,w,inj,card,_,pos,one,zero⟩ :=
    initial_simplex p (ray_hull_centered z) (row_frame_spark R enough)
  let _ : Fintype I := hi
  let A : Finset V := Finset.univ.image f
  have cardA : A.card=d+1 := by rw [Finset.card_image_of_injective _ inj,Finset.card_univ,card]
  let F (i : I) : DualPivot.Bases V d := ⟨A.erase (f i),by
    rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),cardA]; omega⟩
  let r (i : I) : V→ℝ := (R.row (F i) 1).val
  have hr (i : I) : r i∈H := (R.row (F i) 1).property
  have fit (j i : I) (ne : i≠j) : r j (f i)=1 :=
    R.on_basis (F j) 1 (f i) (Finset.mem_erase.mpr ⟨fun h=>ne (inj h),
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩)
  have bal (a : V→ℝ) (ha : a∈H) : ∑ i,w i*a (f i)=0 := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp ha
    have zv (j : Fin d) : ∑ i,w i*θ j (f i)=0 := by
      have e := congrFun zero j
      simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,p] using e
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    have eq : ∑ i,w i*(c j*θ j (f i)) = c j * ∑ i,w i*θ j (f i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [eq,zv,mul_zero]
  have balance (i : I) : ∑ j,w j*r i (f j)=0 := bal _ (hr i)
  have ext (a : V→ℝ) (ha : a∈H) (b : V→ℝ) (hb : b∈H)
      (eq : ∀ i,a (f i)=b (f i)) : a=b := by
    let i : I := Classical.choice (Fintype.card_pos_iff.mp (by rw [card]; omega))
    have h : (⟨a,ha⟩ : H)=⟨b,hb⟩ := by
      apply R.determines (F i)
      intro j hj
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hj)
      exact eq k
    exact congrArg (fun x : H=>x.val) h
  let s := startSupport f r
  have feas (i : I) : DualPivot.Feasible s ⟨r i,hr i⟩ :=
    fun v=>(start_row_feasible pos one fit balance i inj v).1
  have inactive (a : H) (ha : DualPivot.Feasible s a) {v : V} (hv : v∉Set.range f) : a.val v<s v := by
    have f1 (i : I) : a.val (f i)≤1 := by simpa [s,startSupport] using ha (f i)
    obtain ⟨c,cn,cs,ce⟩ := simplex_row_decomp pos one fit balance H hr bal ext a.property f1
    have some : ∃ i, 0<c i := by
      by_contra! h
      have zero : ∑ i,c i=0 := Finset.sum_eq_zero (fun i _=>le_antisymm (h i) (cn i))
      exact one_ne_zero (cs.symm.trans zero)
    obtain ⟨i,ci⟩ := some
    have read := congrFun ce v
    rw [Finset.sum_apply] at read
    simp only [Pi.smul_apply,smul_eq_mul] at read
    rw [read,← one_mul (s v),← cs,Finset.sum_mul]
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (inactive_slack (r:=r) j hv).le (cn j)
    exact ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left (inactive_slack (r:=r) i hv) ci⟩
  have active_range (a : H) (ha : DualPivot.Feasible s a) : DualPivot.active s a ⊆ A := by
    intro v hv
    by_contra! out
    have no : v∉Set.range f := by
      rintro ⟨i,rfl⟩
      exact out (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    exact (inactive a ha no).ne (DualPivot.mem_active.mp hv)
  have simple (a : DualPivot.Nodes H s) : (DualPivot.active s a.val).card=d := by
    have sub := active_range a.val a.property.1
    have le := Finset.card_le_card sub
    rw [cardA] at le
    have lower := DualPivot.enough_tight a dim
    by_contra ne
    have full : (DualPivot.active s a.val).card=d+1 := by omega
    have eq := Finset.eq_of_subset_of_card_le sub (by rw [cardA,full])
    have read (i : I) : a.val.val (f i)=1 := by
      have hv : f i∈A := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      have hv' : f i∈DualPivot.active s a.val := by rw [eq]; exact hv
      have h := DualPivot.mem_active.mp hv'
      simpa [s,startSupport] using h
    have e := bal a.val.val a.val.property
    simp_rw [read,mul_one,one] at e
    exact one_ne_zero e
  have contacts (v : V) : DualPivot.Contact H s v ↔ v∈Set.range f := by
    constructor
    · rintro ⟨a,ha,eq⟩
      by_contra no
      exact (inactive a ha no).ne eq
    · rintro ⟨i,rfl⟩
      obtain ⟨j,ne⟩  := Fintype.exists_ne_of_one_lt_card (show 1<Fintype.card I by rw [card]; omega) i
      exact ⟨⟨r j,hr j⟩,feas j,(start_row_feasible pos one fit balance j inj (f i)).2.mpr ⟨i,ne.symm,rfl⟩⟩
  refine ⟨s,startSupport_positive,simple,A,cardA,fun v=>?_,fun v hv=>?_⟩
  · rw [contacts]
    simp [A]
  · simp [s,startSupport,(contacts v).mp hv]

#print axioms initial_physical_support
end KiwiLean.R420.Wall
