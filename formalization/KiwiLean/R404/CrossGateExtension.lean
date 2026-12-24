import KiwiLean.R404.CrossGates
import KiwiLean.R404.Dec23StripWindowCore

/-! Extend the horizontal pair by two long crossings with transverse
connectors. The connectors are strictly outside the vertical strip, so
the local Harris inequality applies to this mixed-colour event. -/

noncomputable section
namespace KiwiLean.R404.Triangular.Nolin.Gates
open Set MeasureTheory KiwiLean.R398.Arm RectPivotal

def rail (r : ℕ) : Set Config :=
  horizontalRect (2*(r:ℤ)) (-r) (32*r) (2*r) ∩ verticalRect (2*(r:ℤ)) (-r) (2*r) (2*r)

private def sides (r : ℕ) : Set Site :=
  {z | r < z.1.natAbs ∧ z.1.natAbs ≤ 34*r ∧ z.2.natAbs ≤ r}

private theorem finite_sides (r : ℕ) : (sides r).Finite := by
  apply (finite_boxAround 0 (34*r)).subset
  rintro z ⟨_,hi,lo⟩
  simp only [boxAround,mem_ofPred_eq,latticeDist,sub_zero,siteRadius]
  omega

private theorem rail_reads {r : ℕ} (rp : 0 < r) : ReadsColors (sides r) (rail r) := by
  intro ω ν he
  apply and_congr
  · apply local_horizontalRect
    rintro z ⟨⟨a,b⟩,c,d⟩
    exact he (show z ∈ sides r by unfold sides; simp only [mem_ofPred_eq]; omega)
  · apply local_verticalRect
    rintro z ⟨⟨a,b⟩,c,d⟩
    exact he (show z ∈ sides r by unfold sides; simp only [mem_ofPred_eq]; omega)

private theorem rail_inc (r : ℕ) : IncreasingColors (rail r) :=
  upper_increasing ((upper_horizontalRect ..).inter (upper_verticalRect ..))

private theorem rail_joins {r : ℕ} (rp : 0 < r) {ω : Config} (h : ω ∈ spoke r (4*r))
    (ok : ω ∈ rail r) : ω ∈ spoke r (34*r) := by
  let V := fun d : ℕ => (openSites ω ∩ track r d) \ {0}
  let l := 2*(r:ℤ)
  let A := openSites ω ∩ axisRectangle l (-r) (32*r) (2*r)
  let M := openSites ω ∩ axisRectangle l (-r) (2*r) (2*r)
  let E := V (34*r)
  have old : V (4*r) ⊆ E := by
    rintro z ⟨⟨col,a,b,c,d⟩,nz⟩
    exact ⟨⟨col,a,by omega,c,d⟩,nz⟩
  have wide : A ⊆ E := by
    rintro z ⟨col,⟨a,b⟩,c,d⟩
    dsimp [l] at a b
    refine ⟨⟨col,by omega,by omega,by omega,by omega⟩,?_⟩
    intro eq
    rw [show z = 0 from eq] at a
    simp at a
    omega
  have square : M ⊆ A := by
    rintro z ⟨col,⟨a,b⟩,c,d⟩
    exact ⟨col,⟨a,by omega⟩,c,d⟩
  obtain ⟨u,v,adj,ve,w⟩ := h
  obtain ⟨a,b,ha,hb,along⟩ := ok.1
  obtain ⟨x,y,hx,hy,up⟩ := ok.2
  have p := w.restrict_of_component (V:={z | Walk (V (4*r)) u z}) (fun _ hz => hz)
  have q := (along.symm.restrict_of_component (V:={z | Walk A b z}) (fun _ hz => hz)).symm
  have gap : l < l + ((2*r:ℕ):ℤ) := by omega
  have before : u.1 ≤ l := by
    have low : u.1 ≤ 1 := by simpa using adjacent_first_le adj
    dsimp [l]; omega
  obtain ⟨a₁,b₁,ha₁,hb₁,P⟩ := p.crosses_coordinate_slab gap before (by dsimp [l]; omega)
  obtain ⟨a₂,b₂,ha₂,hb₂,Q⟩ := q.crosses_coordinate_slab gap ha.le (by dsimp [l]; omega)
  have tru : 0 < 2*r := by omega
  have ms : M ⊆ axisRectangle l (-r) (2*r) (2*r) := inter_subset_right
  obtain ⟨i,hi,wi⟩ := perpendicular_walks_meet tru (by
    rintro z ⟨⟨⟨⟨_,_,_,lo,top⟩,_⟩,_⟩,edge⟩
    exact ⟨edge,lo,by omega⟩) ms ha₁ hb₁ hx hy P up
  obtain ⟨j,hj,wj⟩ := perpendicular_walks_meet tru (by
    rintro z ⟨⟨⟨_,_,bounds⟩,_⟩,edge⟩
    exact ⟨edge,bounds⟩) ms ha₂ hb₂ hx hy Q up
  have first : Walk (V (4*r)) u i := hi.target_mem.1.2
  have last : Walk A b j := hj.target_mem.1.2
  exact ⟨u,b,adj,by omega,(first.mono old).trans
    (((wi.symm.trans wj).mono (square.trans wide)).trans (last.symm.mono wide))⟩

private theorem cross_inc {r a b : ℕ} : IncreasingOnSites (sides r) (cross r a b) := by
  intro ω ν h up same
  refine ⟨pair_mono h.1 (fun z _ _ => up z),pair_mono (ω:=exchange ω) (ν:=exchange ν) h.2 ?_⟩
  intro z _ hz
  have eq := same (show (z.2,z.1) ∉ sides r from fun q => hz.not_gt q.1)
  exact fun yes => (congrArg Bool.not eq).symm.trans yes

theorem grow_pair (p : Icc (0:ℝ) 1) {r : ℕ} (rp : 0 < r) (b : ℕ) :
    (siteLaw p).real (cross r (4*r) b) * (siteLaw p).real (rail r)^2 ≤
      (siteLaw p).real (cross r (34*r) b) := by
  let left := orientConfig false true ⁻¹' rail r
  have refl : ReadsColors (sides r) left := by
    intro ω ν h
    apply rail_reads rp
    rintro z ⟨lo,hi,band⟩
    exact h (show -z ∈ sides r by simpa [sides] using And.intro lo (And.intro hi band))
  have inc : IncreasingColors left :=
    fun {_ _} a larger => rail_inc r a (fun z => larger (-z))
  have eq : (siteLaw p).real left = (siteLaw p).real (rail r) :=
    (measurePreserving_orientConfig false true p).measureReal_preimage
      ((rail_reads rp).measurableSet (finite_sides _)).nullMeasurableSet
  have both := siteLaw_finite_harris p (finite_sides _) (finite_sides _)
    (rail_reads rp) refl (rail_inc _) inc
  rw [eq,← pow_two] at both
  apply (mul_le_mul_of_nonneg_left both measureReal_nonneg).trans
  have read : ReadsColors (sides r) (rail r ∩ left) :=
    fun {_ _} h => and_congr (rail_reads rp h) (refl h)
  apply (siteLaw_partial_harris p (finite_boxAround 0 _) (finite_sides _)
    (cross_reads ..) read cross_inc ((rail_inc _).inter inc)).trans
  refine measureReal_mono ?_
  rintro ω ⟨⟨⟨h,k⟩,vert⟩,a,c⟩
  exact ⟨⟨rail_joins rp h a,rail_joins rp k c⟩,vert⟩

theorem grow_cross (p : Icc (0:ℝ) 1) {r : ℕ} (rp : 0 < r) :
    (siteLaw p).real (cross r (4*r) (4*r)) * (siteLaw p).real (rail r)^2 *
      (siteLaw (unitInterval.symm p)).real (rail r)^2 ≤
      (siteLaw p).real (cross r (34*r) (34*r)) := by
  apply (mul_le_mul_of_nonneg_right (grow_pair p rp (4*r)) (sq_nonneg _)).trans
  rw [cross_exchange, cross_exchange p]
  exact grow_pair _ rp _

#print axioms grow_pair
#print axioms grow_cross
end KiwiLean.R404.Triangular.Nolin.Gates
