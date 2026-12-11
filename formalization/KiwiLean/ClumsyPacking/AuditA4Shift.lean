import KiwiLean.ClumsyPacking.AuditA4Local

namespace KiwiLean.AuditA4
open SimpleGraph

variable {ι : Type*} {k N : ℕ} [NeZero N]
variable (C : ι → Shape k)

omit [NeZero N] in
theorem shift_witness (F : Finset (ι×Torus N))
    (hMax : ∀ i,maximalAt (fun i => reducedCells N (C i)) F i) (a : ι×Torus N) (z : Point) :
    ∃ B ∈ F, ∃ p∈(C a.1).cells, ∃ q∈(C B.1).cells,
      B.2+reducePoint N q=a.2-reducePoint N z+reducePoint N p := by
  obtain ⟨B,hB⟩ := hMax a.1 (a.2-reducePoint N z)
  obtain ⟨hBF,hBH⟩ := Finset.mem_filter.mp hB
  obtain ⟨q,hq,p,hp,H⟩ := mem_hitAnchors.mp hBH
  obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨p',hp',rfl⟩ := Finset.mem_image.mp hp
  exact ⟨B,hBF,p',hp',q',hq',H⟩

theorem ranked_shift (F : Finset (ι×Torus N)) (a B : ι×Torus N) (c : ι)
    (b : Bool) {x : Torus N} {p q : Point} {j : ℕ}
    (hN : 8*(k:ℤ)+4<(N:ℤ)) (hj : j≤k)
    (hp : p∈(C a.1).cells) (hq : q∈(C B.1).cells)
    (ha : a∈blockers (fun i => reducedCells N (C i)) F c x)
    (hB : B∈blockers (fun i => reducedCells N (C i)) F c x)
    (he : B.2+reducePoint N q=a.2-reducePoint N ((j:ℤ) • dir b)+reducePoint N p)
    (hlarge : directionCount (shapeTree (C a.1)) (fun v : ↥(C a.1).cells => v.val)
      (treeRank (C a.1)) (dir b)<j) :
    localMinimum C b x B<localMinimum C b x a := by
  have HN : 2*(2*((k:ℤ)-1))<(N:ℤ) := by linarith
  have Ha := localCell_bound C HN (Finset.mem_filter.mp ha).2 hp
  have HB := localCell_bound C HN (Finset.mem_filter.mp hB).2 hq
  have Hstep : InBox (k:ℤ) ((j:ℤ) • dir b) := by
    cases b <;> simpa [InBox,dir,east,north] using (show (j:ℤ)≤k by exact_mod_cast hj)
  have HE : localCell x B q+((j:ℤ) • dir b)=localCell x a p := by
    have H₁ := inBox_add HB Hstep
    have H₂ : InBox (3*((k:ℤ)-1)+(k:ℤ)) (localCell x a p) := by
      exact ⟨Ha.1.trans (by linarith),Ha.2.trans (by linarith)⟩
    apply eq_of_reduce_eq_inBox (by linarith : 2*(3*((k:ℤ)-1)+(k:ℤ))<(N:ℤ)) H₁ H₂
    simp only [map_add,reduce_localCell]
    rw [show B.2-x+reducePoint N q = B.2+reducePoint N q-x by abel,he]
    abel
  obtain ⟨r,hr,hMin⟩ := localMinimum_realized C b x a
  have Hspan := direction_bounds_span (C a.1) b ⟨r,hr⟩ ⟨p,hp⟩
  have Hspan' := along_local_sub b x a p r
  have HBMin := localMinimum_le C b x B hq
  have Hpos : along b (localCell x a p)=along b (localCell x B q)+(j:ℤ) := by
    have h := congrArg (along b) HE
    cases b <;> simpa [along,dir,east,north] using h.symm
  change along b p-along b r≤_ at Hspan
  omega

#print axioms ranked_shift
end KiwiLean.AuditA4
