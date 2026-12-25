import KiwiLean.R404.Dec25CorridorPixelCover
import KiwiLean.R404.Dec25CorridorMiddlePadding

/-! Rasterization with generic faces. Choose one inflation factor in
(1,2) after all the geometry is fixed. Pixel meshes may not share an
oppositely rounded face, nor any of a specified countable set of old
axial lines. Same-direction ties come only from the very same affine
face, so their microscopic roundings agree at every mesh. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Metric Set Filter
open scoped Topology Classical
variable {E:Type*} [MetricSpace E]

def grow (q:ℝ)(j:Pixel):Pixel:=(j.1,q*j.2)

/-- Finite dual-buffer raster with a free scale that does not change
either of the two comparison inclusions. -/
theorem expandable_pixels (ax:E≃ₜ(ℝ×ℝ)){K:Set E}(kc:IsCompact K){r:ℝ}(rp:0<r):
    ∃F:Finset Pixel,∃d:ℝ,0<d ∧ (∀j∈F,0<j.2) ∧ ∀q∈Ioo (1:ℝ) 2,
      thickening d K ⊆ pixelUnion ax (F.image (grow q)) ∧
      thickening d (pixelUnion ax (F.image (grow q))) ⊆ thickening r K := by
  let U:=thickening (r/2) K
  have half:0<r/2:=by positivity
  have op:=ax.isOpenMap U isOpen_thickening
  have has(x:K):∃b:ℝ,0<b ∧ ball (ax x.val) b ⊆ ax '' U :=
    isOpen_iff.mp op _ (mem_image_of_mem _ (self_subset_thickening half K x.property))
  choose b bp inside using has
  let each(x:K):Pixel:=(ax x.val,b x/2)
  let box(x:K):Set E:=ax ⁻¹' ball (ax x.val) (b x/2)
  obtain ⟨L,sub⟩:=kc.elim_finite_subcover box (fun _=>isOpen_ball.preimage ax.continuous)
    (fun z hz=>mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (half_pos (bp _))⟩)
  let F:=L.image each
  have contained:K⊆pixelUnion ax F:=by
    intro z hz
    obtain ⟨j,hj,hz⟩:=mem_iUnion₂.mp (sub hz)
    exact mem_iUnion₂.mpr ⟨each j,Finset.mem_image_of_mem _ hj,hz⟩
  have good(j)(hj:j∈F):0<j.2:=by
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hj
    exact half_pos (bp x)
  obtain ⟨d,dp,around⟩:=kc.exists_thickening_subset_open (pixelUnion_open ax F) contained
  refine ⟨F,min d (r/2),lt_min dp half,good,?_⟩
  intro q hq
  constructor
  · intro z hz
    obtain ⟨j,hj,mem⟩:=mem_iUnion₂.mp (around ((thickening_mono (min_le_left ..) _) hz))
    refine mem_iUnion₂.mpr ⟨grow q j,Finset.mem_image_of_mem _ hj,?_⟩
    exact ball_subset_ball ((le_mul_iff_one_le_left (good j hj)).mpr hq.1.le) mem
  · intro z hz
    obtain ⟨v,hv,zv⟩:=mem_thickening_iff.mp hz
    obtain ⟨j,hj,mem⟩:=mem_iUnion₂.mp hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hi
    have mag:q*(b x/2) ≤ b x := by nlinarith only [mul_nonneg (sub_nonneg.mpr hq.2.le) (bp x).le]
    have yes:ax v ∈ ax '' U:=inside x (ball_subset_ball mag mem)
    obtain ⟨pt,hpt,eq⟩:=yes
    have vu:v∈U:=ax.injective eq ▸ hpt
    obtain ⟨w,hw,vw⟩:=mem_thickening_iff.mp vu
    refine mem_thickening_iff.mpr ⟨w,hw,?_⟩
    have zclose:=zv.trans_le (min_le_right ..)
    linarith only [dist_triangle z v w,zclose,vw]

theorem generic_affine_values {I:Type*} [Countable I] (a b:I→ℝ)
    {l u:ℝ}(wide:l<u):
    ∃q∈Ioo l u,∀i j,a i+b i*q=a j+b j*q → a i=a j ∧ b i=b j := by
  let bad:Set ℝ:=range (fun v:I×I=>(a v.2-a v.1)/(b v.1-b v.2))
  have small:bad.Countable:=countable_range _
  obtain ⟨q,hq,admiss⟩:=(small.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr wide)
  refine ⟨q,admiss,?_⟩
  intro i j eq
  by_cases same:b i=b j
  · exact ⟨by linarith only [eq,same ▸ eq],same⟩
  · exfalso
    apply hq
    refine ⟨(i,j),(div_eq_iff (sub_ne_zero.mpr same)).mpr ?_⟩
    nlinarith only [eq]

/-- Every entry (pixel,axis,direction) is allowed, and all old boundary
levels may be thrown in at once, from all members of a finite panel. -/
theorem common_regular_pixels {I:Type*}[Countable I](F:I→Pixel)(pos:∀i,0<(F i).2)
    (old:Set ℝ)(hc:old.Countable):
    ∃q∈Ioo (1:ℝ) 2, ∀(a:Bool)(i j:I),
      let x:=fun i=>if a then (F i).1.1 else (F i).1.2
      x i-q*(F i).2≠x j+q*(F j).2 ∧ x i-q*(F i).2∉old ∧ x i+q*(F i).2∉old := by
  let _ : Countable ↥old:=hc.to_subtype
  let center :(Bool×Bool×I)⊕(↥old)→ℝ:=Sum.elim (fun v=>
    if v.1 then (F v.2.2).1.1 else (F v.2.2).1.2) (fun v=>v.val)
  let slope :(Bool×Bool×I)⊕(↥old)→ℝ:=Sum.elim (fun v=>
    if v.2.1 then (F v.2.2).2 else -(F v.2.2).2) (fun _=>0)
  obtain ⟨q,hq,all⟩:=generic_affine_values center slope (show (1:ℝ)<2 by norm_num)
  refine ⟨q,hq,?_⟩
  intro a i j
  dsimp only
  let x:(I→ℝ):=fun k=>if a then (F k).1.1 else (F k).1.2
  have lo(k:I):center (.inl (a,false,k))+slope (.inl (a,false,k))*q=x k-q*(F k).2 := by
    change x k+(-(F k).2)*q=x k-q*(F k).2
    ring
  have hi(k:I):center (.inl (a,true,k))+slope (.inl (a,true,k))*q=x k+q*(F k).2 := by
    change x k+(F k).2*q=x k+q*(F k).2
    ring
  have v(t:↥old) : center (.inr t)+slope (.inr t)*q=t.val := by simp [center,slope]
  refine ⟨?_,?_,?_⟩
  · intro eq
    have s:= (all _ _ ((lo i).trans (eq.trans (hi j).symm))).2
    change -(F i).2=(F j).2 at s
    linarith only [s,pos i,pos j]
  · intro h
    let t:↥old:=⟨x i-q*(F i).2,h⟩
    have s:=(all _ _ ((lo i).trans (v t).symm)).2
    change -(F i).2=0 at s
    linarith only [s,pos i]
  · intro h
    let t:↥old:=⟨x i+q*(F i).2,h⟩
    have s:=(all _ _ ((hi i).trans (v t).symm)).2
    change (F i).2=0 at s
    linarith only [s,pos i]

#print axioms expandable_pixels
#print axioms common_regular_pixels
end KiwiLean.R404.GPSRoom
end

