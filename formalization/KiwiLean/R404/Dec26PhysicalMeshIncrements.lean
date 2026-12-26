import KiwiLean.R404.Dec26PhysicalEveryMeshEdit
import KiwiLean.R404.Dec26TrueMixedRecovery
/-! Genuine bounded increments of the mesh on the same field.
Every terminal, exterior board and colour in a finite joint programme
gets moved at the same time. No averaging, recoupling, or independence. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open KiwiLean.R398.Arm (critical)
open scoped Classical Topology BigOperators
noncomputable section

theorem nested_bounds {D P:Rect}{B:ℕ}(bd:coordBound D B)(h:P.inside D):coordBound P B:=by
  dsimp only [coordBound,Rect.inside] at bd h ⊢
  omega

theorem bounded_step_dilation {A:Rect}{B:ℕ}(v:validRect A)(bd:coordBound A B)(j n:ℕ):
    nearEdges (Frame.scaleRect A (n+j)) (Frame.scaleRect A n) (B*j):=by
  have move (x:ℤ)(l:-(B:ℤ)≤x)(r:x≤B):-((B*j:ℕ):ℤ)≤x*j ∧ x*j≤((B*j:ℕ):ℤ):=by
    obtain ⟨hl,hr⟩:=And.intro (mul_le_mul_of_nonneg_right l (Int.natCast_nonneg j))
       (mul_le_mul_of_nonneg_right r (Int.natCast_nonneg j))
    push_cast
    simpa only [neg_mul] using And.intro hl hr
  obtain ⟨l,r,b,t⟩:=bd
  have a:=move A.xlo l (v.1.trans r)
  have f:=move A.xhi (l.trans v.1) r
  have c:=move A.ylo b (v.2.trans t)
  have g:=move A.yhi (b.trans v.2) t
  dsimp only [nearEdges,Frame.scaleRect,Rect.inside,Rect.grow]
  push_cast at a f c g ⊢
  simp only [mul_add]
  omega

theorem actual_mesh_step {D P Q:Rect}(dx:D.xlo<D.xhi)(dy:D.ylo<D.yhi)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(off:Disjoint P.sites Q.sites)
    (aligned:∀δ:ℝ,0<δ → ∃A:ℕ,0<A ∧ ∀e:ℕ,∀ᶠ n:ℕ in atTop,∀B:Rect,(Frame.scaleRect D (A*n)).inside B →
      B.inside ((Frame.scaleRect D (A*n)).grow e) → (siteLaw critical).real (fixedPortsEdit D P Q B (A*n))<δ)
    (micro:∀w e:ℕ,∀δ:ℝ,0<δ→∀ᶠ n:ℕ in atTop,boundedPortFee (siteLaw critical) (n*w) n e δ)
    (j:ℕ){ε:ℝ}(ep:0<ε):
    ∀ᶠ n:ℕ in atTop,∀b:Bool,(siteLaw critical).real (clash (Frame.scaleRect D n) (Frame.scaleRect P n)
      (Frame.scaleRect Q n) (Frame.scaleRect D (n+j)) (Frame.scaleRect P (n+j)) (Frame.scaleRect Q (n+j)) b)<ε:=by
  obtain ⟨B,_,bound⟩:=some_coord_bound D
  filter_upwards [same_mesh_edit_of_aligned dx dy vp vq pin qin off aligned micro (B*j) ep] with n charge
  exact charge _ _ _ (bounded_step_dilation ⟨dx.le,dy.le⟩ bound _ _)
      (bounded_step_dilation vp (nested_bounds bound pin) _ _) (bounded_step_dilation vq (nested_bounds bound qin) _ _)
      (dilation_nested pin _) (dilation_nested qin _) (dilation_valid vp _) (dilation_valid vq _)

theorem one_field_joint_step {I:Type}[Fintype I](F:I→ℕ→Set Config)(j:ℕ)
    (individual:∀i,∀δ:ℝ,0<δ→∀ᶠ n:ℕ in atTop,(siteLaw critical).real
      {ω|¬(ω∈F i n↔ω∈F i (n+j))}<δ)(score:(I→Prop)→Prop){ε:ℝ}(ep:0<ε):
    ∀ᶠ n:ℕ in atTop,|(siteLaw critical).real {ω|score (fun i=>ω∈F i (n+j))}-
      (siteLaw critical).real {ω|score (fun i=>ω∈F i n)}|<ε:=by
  let δ:ℝ:=ε/((Fintype.card I:ℝ)+1)
  have dp:0<δ:=by dsimp only [δ];positivity
  have cash:((Fintype.card I:ℝ)+1)*δ=ε:=by
    dsimp only [δ];field_simp
  have small:(Fintype.card I:ℝ)*δ<ε:=by linarith only [cash,dp]
  filter_upwards [Filter.eventually_all.mpr (fun i=>individual i δ dp)] with n current
  let wrong:=fun i=>{ω:Config|¬(ω∈F i n↔ω∈F i (n+j))}
  have cost:(siteLaw critical).real (⋃i,wrong i)≤(Fintype.card I:ℝ)*δ:=by
    apply (measureReal_iUnion_fintype_le ..).trans
    calc ∑i,(siteLaw critical).real (wrong i)≤∑_i:I,δ:=Finset.sum_le_sum (fun i _=>(current i).le)
         _=_:=by simp
  let Wm:={ω:Config|score (fun i=>ω∈F i n)}
  let Wn:={ω:Config|score (fun i=>ω∈F i (n+j))}
  have same {ω:Config}(out:ω∉⋃i,wrong i):ω∈Wm↔ω∈Wn:=by
    apply iff_of_eq
    apply congrArg score
    funext i
    apply propext
    exact not_not.mp (fun h=>out (mem_iUnion.mpr ⟨i,h⟩))
  have sub (A B:Set Config)(h:∀ω,ω∉⋃i,wrong i→(ω∈A→ω∈B)):
      (siteLaw critical).real A-(siteLaw critical).real B≤(siteLaw critical).real (⋃i,wrong i):=by
    apply sub_le_iff_le_add'.mpr
    apply (measureReal_mono (s₂:=B∪(⋃i,wrong i)) _).trans (measureReal_union_le ..)
    intro ω hit
    by_cases loss:ω∈⋃i,wrong i
    · exact Or.inr loss
    exact Or.inl (h ω loss hit)
  apply abs_sub_lt_iff.mpr
  exact ⟨(sub Wn Wm (fun _ h=>(same h).mpr)).trans_lt (cost.trans_lt small),
    (sub Wm Wn (fun _ h=>(same h).mp)).trans_lt (cost.trans_lt small)⟩

#print axioms actual_mesh_step
#print axioms one_field_joint_step
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

