module

public import KiwiLean.P1aSupport.P1aNormalizedSites

@[expose] public section

namespace KiwiLean.P1a
open Set Filter
open scoped BigOperators Topology

noncomputable def rayWeight {P C T : Type*} [Fintype C] [DecidableEq T]
    (kind : C→T) (weights : P→C→ℝ) (l : P) (t : T) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c => kind c=t), weights l c

noncomputable def centeredTypes {P T : Type*} [Fintype T]
    (w : P→T→ℝ) (l : P) (t : T) : ℝ :=
  w l t-(∑ s,w l s)/Fintype.card T

noncomputable def centeredRows {P T : Type*} [Fintype P]
    (w : P→T→ℝ) (l : P) (t : T) : ℝ :=
  w l t-(∑ m,w m t)/Fintype.card P

noncomputable def cloneRayMap {P C T : Type*} [Fintype P] [Fintype C] [Fintype T] [DecidableEq T]
    (kind : C→T) (weights : P→C→ℝ) : P→T→ℝ :=
  centeredRows (centeredTypes (rayWeight kind weights))

/-- The reduced type vector determines a nonnegative vector with a zero
coordinate uniquely: their difference is constant, and each has a zero. -/
theorem type_centering_injective_on_incomplete {P T : Type*} [Fintype T]
    (w : P→T→ℝ) (l m : P) (hw : ∀ l t,0≤w l t)
    (hz : ∀ l,∃ t,w l t=0)
    (h : ∀ t,centeredTypes w l t=centeredTypes w m t) : ∀ t,w l t=w m t := by
  obtain ⟨i,hi⟩ := hz l
  obtain ⟨j,hj⟩ := hz m
  have H (t : T) := h t
  simp only [centeredTypes] at H
  intro t
  have hI := H i
  have hJ := H j
  rw [hi] at hI
  rw [hj] at hJ
  linarith [H t,hw m i,hw l j]

/-- At each row, a positive type would need a positive clone of that type. -/
theorem rayWeight_positive_iff {P C T : Type*} [Fintype C] [DecidableEq T]
    (kind : C→T) (f : P→C→ℝ) (hf : ∀ l c,0≤f l c) (l : P) (t : T) :
    0<rayWeight kind f l t ↔ ∃ c,kind c=t ∧ 0<f l c := by
  classical
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge (Finset.sum_nonpos (fun c hc => h' c (Finset.mem_filter.mp hc).2))) h
  · rintro ⟨c,hc,h⟩
    exact h.trans_le (Finset.single_le_sum (fun c _ => hf l c)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ c,hc⟩))

/-- The doubly centered simplex-ray map of a clone face cannot vanish.
Each clone occurs in at most one row, each row misses some type, and
each type has fewer clones than there are rows. -/
theorem cloneRayMap_nonzero {P C T : Type*} [Fintype P] [Fintype C] [Fintype T] [DecidableEq T]
    (kind : C→T) (f : P→C→ℝ) (hf : ∀ l c,0≤f l c)
    (hrow : ∀ l,∃ t,∀ c,kind c=t → f l c=0)
    (hcol : ∀ l m c,0<f l c → 0<f m c → l=m)
    (hcap : ∀ t,(Finset.univ.filter (fun c => kind c=t)).card<Fintype.card P)
    (hpos : ∃ l c,0<f l c) :
    cloneRayMap kind f≠0 := by
  classical
  let w := rayWeight kind f
  have hn (l : P) (t : T) : 0≤w l t := Finset.sum_nonneg fun c _ => hf l c
  have hz (l : P) : ∃ t,w l t=0 := by
    obtain ⟨t,ht⟩ := hrow l
    exact ⟨t,Finset.sum_eq_zero fun c hc => ht c ((Finset.mem_filter.mp hc).2)⟩
  intro h
  have HC (l : P) (t : T) : centeredTypes w l t =
      (∑ m,centeredTypes w m t)/Fintype.card P := by
    have H := congrFun (congrFun h l) t
    change centeredTypes w l t-(∑ m,centeredTypes w m t)/Fintype.card P=0 at H
    exact sub_eq_zero.mp H
  obtain ⟨l,c,hc⟩ := hpos
  let t := kind c
  have hm (m : P) : 0<w m t := by
    have H := type_centering_injective_on_incomplete w m l hn hz
      (fun s => (HC m s).trans (HC l s).symm)
    rw [H t]
    exact (rayWeight_positive_iff kind f hf l t).mpr ⟨c,rfl,hc⟩
  choose a ha hap using fun m => (rayWeight_positive_iff kind f hf m t).mp (hm m)
  let A (m : P) : ↥(Finset.univ.filter (fun c => kind c=t)) :=
    ⟨a m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha m⟩⟩
  have hi : Function.Injective A := by
    intro x y he
    have H : a x=a y := congrArg Subtype.val he
    exact hcol x y (a x) (hap x) (H ▸ hap y)
  have hc' := Fintype.card_le_of_injective A hi
  rw [Fintype.card_coe] at hc'
  exact (not_le_of_gt (hcap t)) hc'

theorem cloneRayMap_relabel {P C T : Type*} [Fintype P] [Fintype C] [Fintype T] [DecidableEq T]
    (kind : C→T) (f : P→C→ℝ) (e : P≃P) :
    cloneRayMap kind (f ∘ e) = cloneRayMap kind f ∘ e := by
  funext l t
  have H : centeredTypes (rayWeight kind (f ∘ e)) =
      (centeredTypes (rayWeight kind f)) ∘ e := rfl
  change centeredRows (centeredTypes (rayWeight kind (f ∘ e))) l t =
    centeredRows (centeredTypes (rayWeight kind f)) (e l) t
  rw [H]
  unfold centeredRows
  change _ - (∑ m,centeredTypes (rayWeight kind f) (e m) t)/Fintype.card P = _
  rw [e.sum_comp (fun m => centeredTypes (rayWeight kind f) m t)]
  rfl

#print axioms cloneRayMap_nonzero
#print axioms cloneRayMap_relabel
end KiwiLean.P1a
