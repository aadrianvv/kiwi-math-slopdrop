import KiwiLean.R398.KSFirstHit

/-! A selected loop component containing a disorder is a path.
The existence of a second disorder comes from parity on the
connected component; uniqueness comes from degree saturation
along the actual simple path. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set
open scoped BigOperators Classical
noncomputable section

namespace HalfGraph

variable {V E : Type*} (g : HalfGraph V E) [Fintype E]

theorem one_neighbor {σ : E → ZMod 2} {x y z : V}
    (deg : g.selectedDegree σ x ≤ 1) (h : (g.selected σ).Adj x y)
    (k : (g.selected σ).Adj x z) : y=z := by
  obtain ⟨e,he,se⟩ := h
  obtain ⟨f,hf,sf⟩ := k
  have eq := g.next_unique (prev := none) (deg.trans (by decide : 1≤2)) deg
    ⟨(g.joins_incident he).1,se⟩ ⟨(g.joins_incident hf).1,sf⟩
    (by intro h; cases h) (by intro h; cases h)
  subst f
  exact g.otherEnd_unique he hf

theorem two_neighbors {σ : E → ZMod 2} {x a b w : V} (deg : g.selectedDegree σ x ≤ 2)
    (ne : a ≠ b) (ha : (g.selected σ).Adj x a) (hb : (g.selected σ).Adj x b)
    (hw : (g.selected σ).Adj x w) : w=a ∨ w=b := by
  by_cases wa : w=a
  · exact Or.inl wa
  · right
    obtain ⟨e,he,se⟩ := ha
    obtain ⟨f,hf,sf⟩ := hb
    obtain ⟨k,hk,sk⟩ := hw
    have nf : some f ≠ some e := fun eq => ne (by
      have fe := Option.some.inj eq
      subst f
      exact g.otherEnd_unique he hf)
    have nk : some k ≠ some e := fun eq => wa (by
      have ke := Option.some.inj eq
      subst k
      exact g.otherEnd_unique hk he)
    have same := g.next_unique deg (show g.PreviousOK σ x (some e) from ⟨(g.joins_incident he).1,se⟩)
      ⟨(g.joins_incident hk).1,sk⟩ ⟨(g.joins_incident hf).1,sf⟩ nk nf
    subst k
    exact g.otherEnd_unique hk hf

private theorem path_internal_neighbors {H : SimpleGraph V} {x y : V}
    {p : H.Walk x y} (hp : p.IsPath) {i : ℕ} (i0 : 0 < i) (ilen : i < p.length) :
    ∃ a b, a∈p.support ∧ b∈p.support ∧ a≠b ∧ H.Adj (p.getVert i) a ∧ H.Adj (p.getVert i) b := by
  have prev := p.adj_getVert_succ (i := i-1) (by omega)
  rw [show i-1+1=i by omega] at prev
  refine ⟨p.getVert (i-1),p.getVert (i+1),p.getVert_mem_support _,p.getVert_mem_support _,?_,
    prev.symm,p.adj_getVert_succ ilen⟩
  intro eq
  have ii := hp.getVert_injOn (show i-1 ≤ p.length by omega) (show i+1 ≤ p.length by omega) eq
  omega

theorem selected_path_saturated {σ : E → ZMod 2} {H : SimpleGraph V} (sub : H ≤ g.selected σ)
    (bounds : ∀ w, g.selectedDegree σ w ≤ 2) {u v : V} (uv : u ≠ v)
    (hu : g.selectedDegree σ u ≤ 1) (hv : g.selectedDegree σ v ≤ 1)
    {p : H.Walk u v} (hp : p.IsPath) :
    ∀ x ∈ p.support, ∀ y, (g.selected σ).Adj x y → y ∈ p.support := by
  intro x hx y hy
  obtain ⟨i,rfl,ilen⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  have pnon : 0 < p.length := SimpleGraph.Walk.not_nil_iff_lt_length.mp (p.not_nil_of_ne uv)
  rcases Nat.eq_zero_or_pos i with rfl|ipos
  · rw [p.getVert_zero] at hy
    have edge : (g.selected σ).Adj u (p.getVert 1) := sub (p.adj_snd (p.not_nil_of_ne uv))
    rw [g.one_neighbor hu hy edge]
    exact p.getVert_mem_support _
  rcases lt_or_eq_of_le ilen with ilt|eq
  · obtain ⟨a,b,ha,hb,ab,xa,xb⟩ := path_internal_neighbors hp ipos ilt
    rcases g.two_neighbors (bounds _) ab (sub xa) (sub xb) hy with rfl|rfl
    · exact ha
    · exact hb
  · subst i
    rw [p.getVert_length] at hy
    have e := p.adj_getVert_succ (i := p.length-1) (by omega)
    rw [show p.length-1+1=p.length by omega,p.getVert_length] at e
    rw [g.one_neighbor hv hy (sub e.symm)]
    exact p.getVert_mem_support _

theorem marked_on_path_endpoint {σ : E → ZMod 2} {H : SimpleGraph V} (sub : H ≤ g.selected σ)
    {u v : V} {p : H.Walk u v} (hp : p.IsPath)
    {x : V} (hx : x ∈ p.support) (deg : g.selectedDegree σ x ≤ 1) :
    x=u ∨ x=v := by
  obtain ⟨i,rfl,ilen⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hx
  rcases Nat.eq_zero_or_pos i with rfl|ipos
  · exact Or.inl p.getVert_zero
  rcases lt_or_eq_of_le ilen with hi|eq
  · obtain ⟨a,b,ha,hb,ab,xa,xb⟩ := path_internal_neighbors hp ipos hi
    exact (ab (g.one_neighbor deg (sub xa) (sub xb))).elim
  · subst i
    exact Or.inr p.getVert_length

theorem reachable_stays {H : SimpleGraph V} {S : Set V}
    (closed : ∀ x ∈ S, ∀ y, H.Adj x y → y∈S) {x y : V}
    (hx : x ∈ S) (path : H.Reachable x y) : y∈S := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact hx
  | cons e _ ih => exact ih (closed _ hx _ e)

variable [Fintype V]

theorem boundary_sum_closed (σ : E → ZMod 2) (C : Set V)
    (stable : ∀ x ∈ C, ∀ y, (g.selected σ).Adj x y → y∈C) :
    ∑ x ∈ Finset.univ.filter (fun x => x ∈ C), g.boundary σ x = 0 := by
  unfold boundary
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e _
  rcases bit_cases (σ e) with zz|oo
  · simp [zz]
  have lr : g.left e ∈ C ↔ g.right e ∈ C :=
    ⟨fun h => stable _ h _ ⟨e,Or.inl ⟨rfl,rfl⟩,oo⟩,
      fun h => stable _ h _ ⟨e,Or.inr ⟨rfl,rfl⟩,oo⟩⟩
  calc
    _ = (∑ x ∈ Finset.univ.filter (fun x => x∈C), if x=g.left e then σ e else 0) +
        (∑ x ∈ Finset.univ.filter (fun x => x∈C), if x=g.right e then σ e else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hl : x=g.left e <;> by_cases hr : x=g.right e
      · exact (g.proper e (hl.symm.trans hr)).elim
      · have cond : g.Incident x e := Or.inl hl.symm
        rw [ite_eq_left cond,ite_eq_left hl,ite_eq_right hr,add_zero]
      · have cond : g.Incident x e := Or.inr hr.symm
        rw [ite_eq_left cond,ite_eq_right hl,ite_eq_left hr,zero_add]
      · have cond : ¬g.Incident x e := fun h => h.elim (fun h => hl h.symm) (fun h => hr h.symm)
        rw [ite_eq_right cond,ite_eq_right hl,ite_eq_right hr,zero_add]
    _ = 0 := by
      simp only [Finset.sum_ite_eq',Finset.mem_filter,Finset.mem_univ,true_and,← lr]
      split
      · exact ZModModule.add_self _
      · simp

theorem exists_other_disorder {σ : E → ZMod 2} {x : V} (hx : g.boundary σ x = 1) :
    ∃ y : V, y ≠ x ∧ g.boundary σ y = 1 ∧ (g.selected σ).Reachable x y := by
  by_contra! no
  let C := {y : V | (g.selected σ).Reachable x y}
  have xC : x∈C := SimpleGraph.Reachable.rfl
  have hc : ∀ y ∈ C, ∀ z, (g.selected σ).Adj y z → z∈C :=
    fun _ h _ e => h.trans e.reachable
  have sum := g.boundary_sum_closed σ C hc
  have sum1 : (∑ y ∈ Finset.univ.filter (fun y => y∈C), g.boundary σ y) = 1 := by
    rw [Finset.sum_eq_single x]
    · exact hx
    · intro y hy ne
      have reach : (g.selected σ).Reachable x y := (Finset.mem_filter.mp hy).2
      rcases bit_cases (g.boundary σ y) with q|q
      · exact q
      · exact False.elim (no y ne q reach)
    · intro no
      exact False.elim (no (Finset.mem_filter.mpr ⟨Finset.mem_univ _,xC⟩))
  exact one_ne_zero (sum1.symm.trans sum)

theorem unique_other_disorder {σ : E → ZMod 2} (maximum : ∀ w,g.selectedDegree σ w ≤ 2)
    (marked : ∀ w, g.boundary σ w=1 → g.selectedDegree σ w≤1)
    {x : V} (hx : g.boundary σ x=1) :
    ∃! y : V, y≠x ∧ g.boundary σ y=1 ∧ (g.selected σ).Reachable x y := by
  obtain ⟨y,ne,hy,reach⟩ := g.exists_other_disorder hx
  obtain ⟨p,hp⟩ := reach.exists_isPath
  refine ⟨y,⟨ne,hy,reach⟩,?_⟩
  intro z hz
  have sat := g.selected_path_saturated le_rfl maximum ne.symm (marked x hx) (marked y hy) hp
  have zmem : z ∈ p.support :=
    reachable_stays (S := {w | w∈p.support}) sat p.start_mem_support hz.2.2
  exact (g.marked_on_path_endpoint le_rfl hp zmem (marked z hz.2.1)).resolve_left hz.1

end HalfGraph

#print axioms HalfGraph.boundary_sum_closed
#print axioms HalfGraph.selected_path_saturated
#print axioms HalfGraph.unique_other_disorder

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS

