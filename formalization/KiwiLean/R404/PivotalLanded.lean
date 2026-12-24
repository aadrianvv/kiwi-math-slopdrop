import KiwiLean.R404.PivotalLines

/-! # Charging separated disk arms to marked pivotals

The two open passages concatenate when zero is open. If zero is
closed the two closed passages obstruct any open crossing. The
number of possible marked events is bounded independently of scale. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Real MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel KiwiLean.R398.Arm.Transform.Stop.Cardy
open Nolin Nolin.Gates Clock
open scoped Classical

variable {R m n : ℕ} {D : Pointed (boxAround 0 R)} {z : Triple} {ω : Config}

theorem Landed.iff (h : Landed D z ω) {ν : Config} (same : ∀ i ≠ 0, ν i = ω i) :
    ν ∈ (D.quad (domain_box R) z).event ↔ ν 0 = true := by
  constructor
  · intro yes
    by_contra no
    obtain ⟨x,⟨i,e,hi⟩,y,⟨j,f,hj⟩,path⟩ := yes
    obtain ⟨u,i',e',a,p⟩ := h.below
    obtain ⟨v,j',f',b,q⟩ := h.above
    have off : Disjoint (openSites ν ∩ boxAround 0 R) (usable (boxAround 0 R) ω false) := by
      apply Set.disjoint_left.mpr
      rintro s ⟨hs,_⟩ ⟨_,hs'⟩
      change ν s = true at hs
      have ne : s ≠ 0 := by rintro rfl;exact no hs
      rw [same _ ne,hs'.resolve_left ne] at hs
      exact Bool.false_ne_true hs
    exact opposed inter_subset_right (fun _ hw => hw.1) off e f hi hj path
      ⟨u,v,p.symm.trans q,⟨_,Ioo_subset_Icc_self a,by rw [D.edge_offset e'.mem];exact middle_tile e'.adj⟩,
      ⟨_,Ioo_subset_Icc_self b,by rw [D.edge_offset f'.mem];exact middle_tile f'.adj⟩⟩
  intro yes
  obtain ⟨x,i,e,a,p⟩ := h.left
  obtain ⟨y,j,f,b,q⟩ := h.right
  refine ⟨x,⟨i,e,a.2⟩,y,⟨j,f,b⟩,?_⟩
  apply (p.symm.trans q).mono
  rintro s ⟨hs,h'⟩
  refine ⟨?_,hs⟩
  change ν s = true
  by_cases ne : s = 0
  · exact ne.symm ▸ yes
  rw [same s ne,h'.resolve_left ne]

private theorem toggle_off {ι : Type} {x y : ι} (h : x ≠ y) (a : ι → Bool) :
    flipAt y a x = a x := by
  classical
  exact Function.update_of_ne h _ _

theorem Landed.pivot (h : Landed D z ω) : ω ∈ pivotal (D.quad (domain_box R) z).event 0 := by
  intro eq
  rw [h.iff (ν := ω) (fun _ _ => rfl),h.iff (ν := flipAt 0 ω) (fun _ e => toggle_off e ω)] at eq
  simp [flipAt] at eq

theorem spaced_price (charts : DomainCharts)
    (hn : 32 ≤ n) (hm : 32 ≤ m) (lo : m*n ≤ R) (hi : R < m*n+n)
    {p : ℝ} (pos : 0 ≤ p)
    (step : ∀ Q : Quad, MarkedQuad Q → Q.sites = boxAround 0 R → price Q ≤ p) :
    (siteLaw critical).real (spaced R m) ≤ (1000*(n:ℝ))^4 * p := by
  have rp : 2 ≤ R := by have := Nat.mul_le_mul_right n hm;omega
  obtain ⟨M⟩ := charts _ (domain_box R)
  let D : Pointed (boxAround 0 R) := ⟨M,1,norm_one⟩
  obtain ⟨T,card,part⟩ := sparse_partition D hn hm lo hi
  let full := fun k : T × T × T × T =>
    (D.repoint k.1).quad (domain_box R) (labels k.1 k.2.1 k.2.2.1 k.2.2.2)
  let event := fun k => {ω | MarkedQuad (full k) ∧ ω ∈ pivotal (full k).event 0}
  have sub : spaced R m ⊆ ⋃ k, event k := by
    intro ω hit
    obtain ⟨w⟩ := spaced_lines D rp (by omega) hit
    obtain ⟨s,hs,a,ha,b,hb,c,hc,h⟩ := w.select part
    exact mem_iUnion.mpr ⟨(⟨s,hs⟩,⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩),
      ⟨_,domain_box R,D.repoint s,_,h.tip,h.tag,rfl⟩,h.pivot⟩
  have bound (k : T × T × T × T) : (siteLaw critical).real (event k) ≤ p := by
    by_cases ok : MarkedQuad (full k)
    · exact (measureReal_mono (show event k ⊆ pivotal (full k).event 0 from fun _ h => h.2)).trans
        (step _ ok rfl)
    simpa [event,ok] using pos
  refine ((measureReal_mono sub).trans (measureReal_iUnion_fintype_le event)).trans
    ((Finset.sum_le_sum (fun k _ => bound k)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ pos
  simp only [Fintype.card_prod,Fintype.card_coe,Nat.cast_mul]
  have low : (T.card:ℝ) ≤ 1000*n := by exact_mod_cast card
  convert pow_le_pow_left₀ (Nat.cast_nonneg _) low 4 using 1
  ring

#print axioms spaced_price
end KiwiLean.R404.Triangular.PivotalAngle
