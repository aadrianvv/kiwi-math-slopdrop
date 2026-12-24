module

public import KiwiLean.R420.Crease
public import KiwiLean.R420.Stress
import Mathlib.Tactic.Linarith

public section

/-! # The exposed proper faces give the required graph properties

An affine row is supported on a face when its minimum is attained
exactly on the given vertices. Pivoting from a supporting row to a
second one produces a new tight vertex. This proves both the local
optimality criterion and spanning of overlapping stars.
-/
noncomputable section
namespace KiwiLean.R420
open Module P26a.FaceRing
set_option autoImplicit false

variable {V : Type*} (Δ : Complex V) (B : Submodule ℝ (V → ℝ))

@[expose] def Boundary := ∀ s, Δ.face s ↔
  ∃ b ∈ B, (∀ i, 0 ≤ b i) ∧ (∃ i, 0 < b i) ∧ ∀ i, i ∈ s ↔ b i = 0

@[expose] def adjacent [DecidableEq V] (v w : V) := Δ.face {v,w}

variable {B Δ} [Fintype V] [DecidableEq V]
namespace Boundary
variable (h : Boundary Δ B) {v w : V}

include h in
private theorem pivot {g : V → ℝ} (hg : g ∈ B) {s : Finset V}
    (face : Δ.face s) (zero : ∀ i ∈ s, g i = 0) (pos : ∃ i, 0 < g i) :
    (∃ i, 0 < g i ∧ Δ.face (insert i s)) ∨ ∀ i, i ∉ s → 0 < g i := by
  obtain ⟨f,hf,nonneg,_,eq⟩ := (h s).mp face
  have pn (i) (hi : 0 < g i) : 0 < f i :=
    lt_of_le_of_ne (nonneg i) (fun e => hi.ne' (zero _ ((eq i).mpr e.symm)))
  let S := Finset.univ.filter fun i => 0 < g i
  obtain ⟨a,ha⟩ := pos
  obtain ⟨u,hu,top⟩ := Finset.exists_max_image S (fun i => g i / f i)
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have gu := (Finset.mem_filter.mp hu).2
  let c := g u / f u
  have cp := div_pos gu (pn _ gu)
  let t := c • f - g
  have ge (i) : 0 ≤ t i := by
    change 0 ≤ c * f i - g i
    apply sub_nonneg.mpr
    by_cases hi : 0 < g i
    · exact (div_le_iff₀ (pn _ hi)).mp
        (top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    exact le_trans (not_lt.mp hi) (mul_nonneg cp.le (nonneg i))
  have tu : t u = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ (pn _ gu).ne')
  by_cases good : ∃ i, 0 < t i
  · let r := Finset.univ.filter fun i => t i = 0
    have mem (i) : i ∈ r ↔ t i = 0 := by simp [r]
    left
    refine ⟨u,gu,Δ.down (Finset.insert_subset_iff.mpr ⟨(mem _).mpr tu,?_⟩)
      ((h r).mpr ⟨t,B.sub_mem (B.smul_mem _ hf) hg,ge,good,mem⟩)⟩
    intro i hi
    apply (mem _).mpr
    change c * f i - g i = 0
    rw [(eq i).mp hi,zero _ hi,mul_zero,sub_zero]
  right
  intro i hi
  have e := le_antisymm (not_lt.mp (fun ht => good ⟨i,ht⟩)) (ge i)
  have fpos := lt_of_le_of_ne (nonneg i) (fun z => hi ((eq i).mpr z.symm))
  exact (mul_pos cp fpos).trans_eq (sub_eq_zero.mp e)

omit [Fintype V] [DecidableEq V] in
private theorem fourth (dim : 4 ≤ finrank ℝ B) (v w u : V) :
    ∃ b ∈ B, b v = 0 ∧ b w = 0 ∧ b u = 0 ∧ ∃ i, 0 < b i := by
  let f : B →ₗ[ℝ] ℝ × ℝ × ℝ := {
    toFun := fun b => (b.val v,b.val w,b.val u)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  have ne : f.ker ≠ ⊥ := by
    intro eq
    have up := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
    rw [finrank_prod,finrank_prod,finrank_self] at up
    omega
  obtain ⟨b,hb,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have e : b.val v = 0 ∧ b.val w = 0 ∧ b.val u = 0 := by
    have g : (b.val v,b.val w,b.val u) = (0,0,0) := LinearMap.mem_ker.mp hb
    simpa using g
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (show b.val ≠ 0 from fun z => nz (Subtype.ext z))
  change b.val i ≠ 0 at hi
  rcases hi.lt_or_gt with lt|lt
  · exact ⟨-b.val,B.neg_mem b.property,by simp [e.1],by simp [e.2.1],by simp [e.2.2],
      i,neg_pos.mpr lt⟩
  exact ⟨b.val,b.property,e.1,e.2.1,e.2.2,i,lt⟩

include h in
theorem third (dim : 4 ≤ finrank ℝ B) (edge : adjacent Δ v w) :
    ∃ i, i ∉ ({v,w} : Finset V) ∧ Δ.face {i,v,w} := by
  obtain ⟨_,_,_,⟨a,ha⟩,eq⟩ := (h _).mp edge
  have out := mt (eq a).mp ha.ne'
  obtain ⟨b,hb,bv,bw,ba,pos⟩ := fourth dim v w a
  have zero (i) (hi : i ∈ ({v,w} : Finset V)) : b i = 0 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> assumption
  obtain ⟨i,hi,ok⟩ := (h.pivot hb edge zero pos).resolve_right (fun k => (k _ out).ne' ba)
  exact ⟨i,fun mem => hi.ne' (zero _ mem),ok⟩

include h in
theorem overlap (dim : 4 ≤ finrank ℝ B) (edge : adjacent Δ v w)
    (b : V → ℝ) (hb : b ∈ B) (both : ∀ u, adjacent Δ v u → adjacent Δ w u → b u = 0) :
    b = 0 := by
  obtain ⟨j,out,ok⟩ := h.third dim edge
  have z (i) (hi : Δ.face {i,v,w}) : b i = 0 :=
    both _ (Δ.down (by simp [Finset.insert_subset_iff]) hi) (Δ.down (by simp [Finset.insert_subset_iff]) hi)
  have zero (i) (hi : i ∈ ({v,w} : Finset V)) : b i = 0 :=
    z i (by rwa [Finset.insert_eq_of_mem hi])
  have lower (g : V → ℝ) (mem : g ∈ B) (gp : ∀ i, Δ.face {i,v,w} → g i = 0)
      (gs : ∀ i ∈ ({v,w} : Finset V), g i = 0) (i : V) : g i ≤ 0 := by
    by_contra! p
    obtain ⟨u,gu,hu⟩ := (h.pivot mem edge gs ⟨i,p⟩).resolve_right
      (fun a => (a _ out).ne' (gp _ ok))
    exact gu.ne' (gp _ hu)
  funext i
  exact le_antisymm (lower b hb z zero i)
    (neg_nonpos.mp (lower (-b) (B.neg_mem hb) (fun i hi => by simp [z i hi])
      (fun i hi => by simp [zero i hi]) i))

include h in
theorem graph (dim : 4 ≤ finrank ℝ B) (one : 1 ∈ B) : PolyGraph B (adjacent Δ) where
  refl v := by simp [adjacent,Δ.vertex]
  symm v w e := by simpa [adjacent,Finset.pair_comm w v] using e
  overlap _ _ e := h.overlap dim e
  peak v := by
    obtain ⟨b,hb,nn,_,e⟩ := (h _).mp (Δ.vertex v)
    refine ⟨-b,B.neg_mem hb,fun w ne => neg_lt_neg ?_⟩
    rw [(e v).mp (Finset.mem_singleton_self _)]
    exact lt_of_le_of_ne (nn w) fun z => ne (Finset.mem_singleton.mp ((e w).mpr z.symm))
  rise b hb v w lt := by
    let g := b - b v • (1 : V → ℝ)
    have eq (i) : g i = b i - b v := by simp [g]
    have ok := h.pivot (B.sub_mem hb (B.smul_mem (b v) one)) (Δ.vertex v)
      (by intro i hi; rw [Finset.mem_singleton.mp hi]; exact (eq v).trans (sub_self _))
      ⟨w,(sub_pos.mpr lt).trans_eq (eq w).symm⟩
    rcases ok with ⟨i,p,face⟩|all
    · exact ⟨i,by rwa [adjacent,Finset.pair_comm],sub_pos.mp (p.trans_eq (eq i))⟩
    obtain ⟨i,hi,e⟩ := h.third dim (v:=v) (w:=v) (by simp [adjacent,Δ.vertex])
    simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hi e
    exact ⟨i,by rwa [adjacent,Finset.pair_comm],sub_pos.mp ((all _ hi).trans_eq (eq i))⟩

#print axioms graph
end Boundary
end KiwiLean.R420
