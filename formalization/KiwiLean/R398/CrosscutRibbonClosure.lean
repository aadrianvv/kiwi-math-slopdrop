import KiwiLean.R398.CrosscutRibbonStar

/-! The two literal triangle ribbons start at the upper and lower
vertical wall components. Their barycenters remain accessible
along the whole simple crossing, giving both requested closure
inclusions of CrosscutTwoSides. -/

namespace KiwiLean.R404.Triangular

open Set Relation Filter
open scoped Classical
noncomputable section

namespace RectangleCrossing

open PlaneCell
variable {s : ℕ} (r : RectangleCrossing s)

private theorem left_index_eq_zero (hs : 0 < s) {i : Fin (r.length+2)}
    (hi : (r.path i).1 = (s:ℤ)) : i = 0 := by
  rcases r.sideOnly i (Or.inl hi) with h|h
  · exact h
  · rw [h,r.right] at hi
    have H : (0:ℤ) < s := by exact_mod_cast hs
    omega

private theorem leftWall_trace (hs : 0 < s) {x : Plane} (hx : x.1 = (s:ℝ))
    (ht : x ∈ r.trace) : x = sitePoint (r.path 0) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨t,tI,rfl⟩ := hi
  let a := r.path i.castSucc
  let b := r.path i.succ
  have ha : (s:ℝ) ≤ a.1 := by exact_mod_cast (r.inside i.castSucc).1.1
  have hb : (s:ℝ) ≤ b.1 := by exact_mod_cast (r.inside i.succ).1.1
  change (a.1:ℝ)+t*((b.1:ℝ)-(a.1:ℝ)) = s at hx
  rcases tI.1.eq_or_lt with h|h
  · have hh : a.1 = (s:ℤ) := by rw [← h,zero_mul,add_zero] at hx; exact_mod_cast hx
    have he := r.left_index_eq_zero hs hh
    rw [← h,edgePoint_zero,he]
  · rcases tI.2.eq_or_lt with ht'|ht'
    · have hh : b.1 = (s:ℤ) := by rw [ht'] at hx; exact_mod_cast (show (b.1:ℝ)=s by linarith)
      have he := r.left_index_eq_zero hs hh
      exact (Fin.succ_ne_zero i he).elim
    · have pa : (a.1:ℝ) = s := by
        by_contra hn
        have hA := mul_pos (sub_pos.mpr ht') (sub_pos.mpr (lt_of_le_of_ne ha (Ne.symm hn)))
        have hB := mul_nonneg h.le (sub_nonneg.mpr hb)
        nlinarith
      have pb : (b.1:ℝ) = s := by
        by_contra hn
        have hA := mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ha)
        have hB := mul_pos h (sub_pos.mpr (lt_of_le_of_ne hb (Ne.symm hn)))
        nlinarith
      have hh : b.1 = (s:ℤ) := by exact_mod_cast pb
      exact (Fin.succ_ne_zero i (r.left_index_eq_zero hs hh)).elim

private theorem leftWall_upper (hs : 0 < s) {x : Plane}
    (hx : x.1 = (s:ℝ)) (hy : ((r.path 0).2:ℝ) < x.2) : x ∈ r.upperPlane := by
  let y : Plane := (s,max x.2 (3*(s:ℝ))+1)
  have hy₀ : 3*(s:ℝ) < y.2 := by dsimp [y]; linarith [le_max_right x.2 (3*(s:ℝ))]
  have hy₁ : ((r.path 0).2:ℝ) < y.2 := by dsimp [y]; linarith [le_max_left x.2 (3*(s:ℝ))]
  refine ⟨y,hy₀,?_⟩
  let f (t : ℝ) : Plane := (1-t) • x+t • y
  have hf : Continuous f := by unfold f; fun_prop
  apply JoinedIn.ofLine hf.continuousOn (by simp [f]) (by simp [f])
  rintro w ⟨t,ht,rfl⟩
  have hx' : (f t).1 = s := by change (1-t)*x.1+t*y.1 = s; rw [hx]; dsimp [y]; ring
  have hy' : ((r.path 0).2:ℝ) < (f t).2 := by
    change ((r.path 0).2:ℝ) < (1-t)*x.2+t*y.2
    have h₀ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy.le)
    have h₁ := mul_nonneg ht.1 (sub_nonneg.mpr hy₁.le)
    by_cases hz : t=0
    · simpa [hz] using hy
    · have h₂ := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr hy₁)
      nlinarith
  have hS : 0 ≤ (s:ℝ) := by positivity
  refine ⟨⟨hx'.ge,by rw [hx']; linarith⟩,?_⟩
  intro htrace
  have hh := congrArg Prod.snd (r.leftWall_trace hs hx' htrace)
  exact hy'.ne' hh

private theorem leftWall_lower (hs : 0 < s) {x : Plane}
    (hx : x.1 = (s:ℝ)) (hy : x.2 < ((r.path 0).2:ℝ)) : x ∈ r.lowerPlane := by
  let y : Plane := (s,min x.2 (-(3*(s:ℝ)))-1)
  have hy₀ : y.2 < -(3*(s:ℝ)) := by dsimp [y]; linarith [min_le_right x.2 (-(3*(s:ℝ)))]
  have hy₁ : y.2 < ((r.path 0).2:ℝ) := by dsimp [y]; linarith [min_le_left x.2 (-(3*(s:ℝ)))]
  refine ⟨y,hy₀,?_⟩
  let f (t : ℝ) : Plane := (1-t) • x+t • y
  have hf : Continuous f := by unfold f; fun_prop
  apply JoinedIn.ofLine hf.continuousOn (by simp [f]) (by simp [f])
  rintro w ⟨t,ht,rfl⟩
  have hx' : (f t).1 = s := by change (1-t)*x.1+t*y.1 = s; rw [hx]; dsimp [y]; ring
  have hy' : (f t).2 < ((r.path 0).2:ℝ) := by
    change (1-t)*x.2+t*y.2 < ((r.path 0).2:ℝ)
    have h₀ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hy.le)
    by_cases hz : t=0
    · simpa [hz] using hy
    · have h₂ := mul_pos (lt_of_le_of_ne ht.1 (Ne.symm hz)) (sub_pos.mpr hy₁)
      nlinarith
  have hS : 0 ≤ (s:ℝ) := by positivity
  refine ⟨⟨hx'.ge,by rw [hx']; linarith⟩,?_⟩
  intro htrace
  have hh := congrArg Prod.snd (r.leftWall_trace hs hx' htrace)
  exact hy'.ne hh

private theorem firstCells_accessible (hs : 0 < s) :
    (leftCell (r.edge 0)).barycenter ∈ r.upperPlane ∧
    (rightCell (r.edge 0)).barycenter ∈ r.lowerPlane := by
  let q := r.path 0
  let b := r.path (0 : Fin (r.length+1)).succ
  let k := direction (r.edge 0)
  have hq : q.1 = (s:ℤ) := r.left
  have hS : 0 < (s:ℤ) := by exact_mod_cast hs
  have h₄ : inBand s (star q 4) := by unfold inBand; change (s:ℤ) ≤ q.1 ∧ q.1 < 2*(s:ℤ); omega
  have h₅ : inBand s (star q 5) := by unfold inBand; change (s:ℤ) ≤ q.1 ∧ q.1 < 2*(s:ℤ); omega
  have h₀ : inBand s (star q 0) := by unfold inBand; change (s:ℤ) ≤ q.1 ∧ q.1 < 2*(s:ℤ); omega
  let upper : Plane := (s,(q.2:ℝ)+1/2)
  let lower : Plane := (s,(q.2:ℝ)-1/2)
  have up : upper ∈ r.upperPlane := r.leftWall_upper hs rfl (by dsimp [upper,q]; linarith)
  have lo : lower ∈ r.lowerPlane := r.leftWall_lower hs rfl (by dsimp [lower,q]; linarith)
  have upC : upper ∈ (star q 0).region := by
    change (q.1:ℝ) ≤ s ∧ (q.2:ℝ) ≤ (q.2:ℝ)+1/2 ∧
      (s:ℝ)+((q.2:ℝ)+1/2) ≤ (q.1:ℝ)+q.2+1
    rw [hq,Int.cast_natCast]
    exact ⟨le_rfl,by linarith,by linarith⟩
  have loC : lower ∈ (star q 4).region := by
    change (q.1:ℝ) ≤ s ∧ ((q.2-1:ℤ):ℝ) ≤ (q.2:ℝ)-1/2 ∧
      (s:ℝ)+((q.2:ℝ)-1/2) ≤ (q.1:ℝ)+((q.2-1:ℤ):ℝ)+1
    rw [hq]
    push_cast
    exact ⟨le_rfl,by linarith,by linarith⟩
  have up₀ : (star q 0).barycenter ∈ r.upperPlane := r.mem_upperPlane_of_joinedIn
    (r.joined_to_cell h₀ upC (r.upperPlane_subset up).2).symm up
  have lo₄ : (star q 4).barycenter ∈ r.lowerPlane := r.mem_lowerPlane_of_joinedIn
    (r.joined_to_cell h₄ loC (r.lowerPlane_subset lo).2).symm lo
  have qb : starRay q k = b := direction_ray (r.edge 0)
  have bb : (s:ℤ) < b.1 := by
    have hb : (s:ℤ) ≤ b.1 := (r.inside (0 : Fin (r.length+1)).succ).1.1
    exact lt_of_le_of_ne hb (fun he => Fin.succ_ne_zero _ (r.left_index_eq_zero hs he.symm))
  have kk : k=(4:Fin 6) ∨ k=(5:Fin 6) := by
    have hki : q.1 < (starRay q k).1 := by rw [qb,hq]; exact bb
    revert hki
    generalize k = j
    fin_cases j <;> simp [starRay]
  have e₄ : EdgeBetween (star q 4) (star q 5) (starRay q 4) q := by
    change EdgeBetween (PlaneCell.lower q.1 (q.2-1)) (PlaneCell.upper q.1 (q.2-1)) (q.1+1,q.2-1) q
    simpa only [sub_add_cancel] using EdgeBetween.diagonal q.1 (q.2-1)
  have e₅ : EdgeBetween (star q 0) (star q 5) q (starRay q 5) := EdgeBetween.horizontal q.1 q.2
  change (star q (k+1)).barycenter ∈ r.upperPlane ∧ (star q k).barycenter ∈ r.lowerPlane
  rcases kk with he|he
  · have hmiss : ¬r.PrimalDart q (starRay q 5) := by
      intro hh
      exact (by decide : (5:Fin 6) ≠ 4)
        (starRay_injective q ((r.primalDart_start_only hh).trans (he ▸ qb).symm))
    rw [he]
    exact ⟨r.mem_upperPlane_of_joinedIn (r.joined_cells_of_missing_dart h₀ h₅ e₅ hmiss).symm up₀,lo₄⟩
  · have hmiss : ¬r.PrimalDart (starRay q 4) q := by
      intro hh
      exact (by decide : (4:Fin 6) ≠ 5)
        (starRay_injective q ((r.primalDart_start_only (r.primalDart_symm.mp hh)).trans (he ▸ qb).symm))
    rw [he]
    exact ⟨up₀,r.mem_lowerPlane_of_joinedIn (r.joined_cells_of_missing_dart h₄ h₅ e₄ hmiss).symm lo₄⟩

theorem crossing_cells_accessible (hs : 0 < s) (i : Fin (r.length+1)) :
    (leftCell (r.edge i)).barycenter ∈ r.upperPlane ∧
    (rightCell (r.edge i)).barycenter ∈ r.lowerPlane := by
  refine Fin.induction (r.firstCells_accessible hs) (fun j ih => ?_) i
  have h := r.joined_adjacent_left_right j
  exact ⟨r.mem_upperPlane_of_joinedIn h.1.symm ih.1,r.mem_lowerPlane_of_joinedIn h.2.symm ih.2⟩

theorem trace_subset_both_closures (hs : 0 < s) :
    r.trace ⊆ closure r.upperPlane ∧ r.trace ⊆ closure r.lowerPlane := by
  suffices H : r.trace ⊆ closure r.upperPlane ∩ closure r.lowerPlane by
    exact ⟨H.trans inter_subset_left,H.trans inter_subset_right⟩
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have hAcc := r.crossing_cells_accessible hs i
  have hB := r.crossing_edge_cells_inBand hs i
  have hC : x ∈ (leftCell (r.edge i)).region ∩ (rightCell (r.edge i)).region := by
    rcases oriented_edge_cells (r.edge i) with e|e|e|e
    · exact e.edge_subset_regions hi
    · exact (e.edge_subset_regions hi).symm
    · exact e.edge_subset_regions (edgeImage_symm _ _ ▸ hi)
    · exact (e.edge_subset_regions (edgeImage_symm _ _ ▸ hi)).symm
  exact ⟨r.region_subset_closure_upper hB.1 hAcc.1 hC.1,
    r.region_subset_closure_lower hB.2 hAcc.2 hC.2⟩

end RectangleCrossing

end
end KiwiLean.R404.Triangular
