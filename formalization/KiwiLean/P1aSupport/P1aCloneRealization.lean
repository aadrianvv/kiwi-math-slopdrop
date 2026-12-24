module

public import KiwiLean.P1aSupport.P1aCloneRayMap
public import KiwiLean.P1aSupport.P1aCloneBudget

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

theorem cloneRayMap_continuous {P C T : Type*} [Fintype P] [Fintype C] [Fintype T]
    [DecidableEq T] (kind : C→T) :
    Continuous (cloneRayMap (P := P) kind) := by
  apply continuous_pi
  intro l
  apply continuous_pi
  intro t
  have H (l : P) (t : T) : Continuous (fun f : P→C→ℝ => rayWeight kind f l t) :=
    continuous_finsetSum _ (fun c _ => (continuous_apply c).comp (continuous_apply l))
  have J (l : P) (t : T) : Continuous (fun f : P→C→ℝ =>
      centeredTypes (rayWeight kind f) l t) :=
    (H l t).sub ((continuous_finsetSum _ (fun s _ => H l s)).div_const _)
  exact (J l t).sub ((continuous_finsetSum _ (fun m _ => J m t)).div_const _)

theorem centeredRows_sum {P T : Type*} [Fintype P] [Nonempty P]
    (w : P→T→ℝ) (t : T) : ∑ l,centeredRows w l t=0 := by
  have hp : (Fintype.card P:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α := P)).ne'
  simp [centeredRows,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hp,
    mul_comm (Fintype.card P:ℝ)]

theorem centeredTypes_sum {P T : Type*} [Fintype T] [Nonempty T]
    (w : P→T→ℝ) (l : P) : ∑ t,centeredTypes w l t=0 := by
  have hp : (Fintype.card T:ℝ)≠0 := by exact_mod_cast (Fintype.card_pos (α := T)).ne'
  simp [centeredTypes,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hp,
    mul_comm (Fintype.card T:ℝ)]

theorem cloneRayMap_sum_types {P C T : Type*} [Fintype P] [Fintype C] [Fintype T] [Nonempty T]
    [DecidableEq T] (kind : C→T) (weights : P→C→ℝ) (l : P) :
    ∑ t,cloneRayMap kind weights l t=0 := by
  unfold cloneRayMap centeredRows
  rw [Finset.sum_sub_distrib,centeredTypes_sum,←Finset.sum_div,Finset.sum_comm]
  simp [centeredTypes_sum]

/-- Every clone simplex has a nonzero equivariant ray image, given only
the finite row and column support bounds. -/
theorem clone_budget_ray_nonzero {P L : Type*} [Fintype P] [Fintype L]
    (r : ℕ) (cap : L→ℕ)
    (emb : (Σ i, Fin (cap i)) ↪ Fin r × Fin (Fintype.card P-1))
    (p : P→(Σ i, Fin (cap i))→ℝ)
    (hP : 0<Fintype.card P) (hpos : ∃ l c,0<p l c) (hn : ∀ l c,0≤p l c)
    (hrow : ∀ l, (Finset.univ.filter (fun c => 0<p l c)).card<r)
    (hcol : ∀ l m c,0<p l c → 0<p m c → l=m) :
    cloneRayMap (Prod.fst ∘ emb) p≠0 := by
  classical
  let kind := (Prod.fst ∘ emb : (Σ i, Fin (cap i))→Fin r)
  apply cloneRayMap_nonzero kind p hn _ hcol _ hpos
  · intro l
    by_contra! h
    have H (t : Fin r) : ∃ c,kind c=t ∧ 0<p l c := by
      obtain ⟨c,hc,hnz⟩ := h t
      exact ⟨c,hc,lt_of_le_of_ne (hn l c) (Ne.symm hnz)⟩
    choose c hc hcp using H
    let g (t : Fin r) : ↥(Finset.univ.filter (fun c => 0<p l c)) :=
      ⟨c t,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcp t⟩⟩
    have hg : Function.Injective g := by
      intro i j hh
      have hh' : c i=c j := congrArg Subtype.val hh
      rw [←hc i,←hc j,hh']
    have hCd := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin,Fintype.card_coe] at hCd
    exact (not_le_of_gt (hrow l)) hCd
  · intro t
    let g (c : ↥(Finset.univ.filter (fun c => kind c=t))) := (emb c.val).2
    have hg : Function.Injective g := by
      intro x y he
      apply Subtype.ext
      apply emb.injective
      apply Prod.ext _ he
      exact ((Finset.mem_filter.mp x.property).2).trans ((Finset.mem_filter.mp y.property).2).symm
    have hC := Fintype.card_le_of_injective g hg
    rw [Fintype.card_fin,Fintype.card_coe] at hC
    omega

#print axioms clone_budget_ray_nonzero
end KiwiLean.P1a
