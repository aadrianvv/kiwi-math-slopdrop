import KiwiLean.R404.Dec26TwoOrientationBank
import KiwiLean.R404.Dec26PositivePanelLimit
import KiwiLean.R404.TriangularReservoirArmMoments

/-! Any finite panel of genuine critical (or noncritical) opposite-bank
tests, anywhere and in either axial orientation, is priced using only
positive joint OPEN-segment probabilities. At most ten primitive signals
per query are used, on the very same configuration and with the same
scale indices. No separate mixed coupling, RSW, or independence is used. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.Frame
open Set MeasureTheory Filter RimRead GPSPlane.Cutoff.Moment.Seam GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

abbrev Link := Option (Piece×Piece)
def openSites (ω:Config):Set Site:={z|ω z=true}
def primitive (D:Frame)(b:Bool)(n:ℕ)(v:Link)(ω:Config):Prop:=
  let R:=scaleRect D.roomRect (n+1)
  let pair:=match v with
    |none=>(D.westRect,D.eastRect)
    |some (j,k)=>(D.loPort j,D.hiPort k)
  readIn (openSites ω) b R (scaleRect pair.1 (n+1)) (scaleRect pair.2 (n+1))

def rawVote (D:Frame)(b c:Bool)(n:ℕ)(ω:Config):Prop:=
  let read (O:Set Site):=readIn O b (scaleRect D.roomRect (n+1))
    (scaleRect D.westRect (n+1)) (scaleRect D.eastRect (n+1))
  if c then read (openSites ω) else ¬read (openSites ω)ᶜ

theorem primitive_measurable (D:Frame)(b:Bool)(n:ℕ)(v:Link):
    MeasurableSet {ω|D.primitive b n v ω}:=by
  let O:=(rectangles_turn b (scaleRect D.roomRect (n+1))).sites
  have one (P Q:Set Site):MeasurableSet {ω|across (openSites ω∩O) P Q}:=by
    have eq:{ω|across (openSites ω∩O) P Q}=
        ⋃x:P,⋃y:Q,{ω|Walk (openSites ω∩O) x.val y.val}:=by
      ext w
      simp only [mem_ofPred_eq,mem_iUnion]
      exact ⟨fun ⟨x,hx,y,hy,f⟩=>⟨⟨x,hx⟩,⟨y,hy⟩,f⟩,fun ⟨x,y,f⟩=>⟨_,x.2,_,y.2,f⟩⟩
    rw [eq]
    apply MeasurableSet.iUnion;intro x
    apply MeasurableSet.iUnion;intro y
    apply measurableSet_walk
    intro z
    by_cases h:z∈O
    · have eq:{ω|z∈openSites ω∩O}=(fun ω:Config=>ω z) ⁻¹' ({true}:Set Bool):=by
        ext w
        simp only [openSites,mem_inter_iff,mem_ofPred_eq,h,and_true,mem_preimage,mem_singleton_iff]
      exact eq ▸ (measurableSet_singleton true).preimage (measurable_pi_apply z)
    simp [h]
  cases v
  · exact one _ _
  case some x => obtain ⟨j,k⟩:=x;exact one _ _

theorem vote_rewrite (D:Frame)(b c:Bool)(n:ℕ)(ω:Config):
    D.rawVote b c n ω ↔
      (if c then D.primitive b n none ω else ∃j k,D.primitive b n (some (j,k)) ω):=by
  cases c
  · simp only [rawVote,primitive,Bool.false_eq_true,ite_false]
    let F:=D.scaled (n+1) (Nat.succ_pos n)
    have h:=oriented_dual F b (openSites ω)
    change (¬readIn _ _ _ _ _)↔∃j k,readIn _ _ _ _ _
    have room:F.roomRect=scaleRect D.roomRect (n+1):=rfl
    have west:F.westRect=scaleRect D.westRect (n+1):=rfl
    have east:F.eastRect=scaleRect D.eastRect (n+1):=rfl
    rw [room,west,east] at h
    simpa only [F,scale_lo,scale_hi] using h
  rfl

theorem mixed_prices_from_open {I:Type*} [Fintype I] (D:I→Frame)(b c:I→Bool)
    (μ:ℕ→Measure Config)[∀n,IsFiniteMeasure (μ n)]
    (positive:∀A:Finset (I×Link),∃p:ℝ,Tendsto (fun n=>(μ n).real
      (cylinder (fun j=>{ω|(D j.1).primitive (b j.1) n j.2 ω}) A ∅)) atTop (𝓝 p))
    (accept:(I→Bool)→Prop):
    ∃p:ℝ,Tendsto (fun n=>(μ n).real {ω|accept (fun i=>decide ((D i).rawVote (b i) (c i) n ω))}) atTop (𝓝 p):=by
  classical
  let E:=fun n (j:I×Link)=>{ω|(D j.1).primitive (b j.1) n j.2 ω}
  let source:((I×Link)→Bool)→Prop:=fun w=>accept (fun i=>
    if c i then w (i,none) else decide (∃j k,w (i,some (j,k))=true))
  obtain ⟨p,hp⟩:=finite_formula_from_positive μ E
    (fun n j=>(D j.1).primitive_measurable (b j.1) n j.2) positive source
  refine ⟨p,hp.congr ?_⟩
  intro n
  apply congrArg (μ n).real
  ext ω
  change accept _ ↔ accept _
  have eq:(fun i=>if c i then wireBits (E n) ω (i,none)
      else decide (∃j k,wireBits (E n) ω (i,some (j,k))=true))=
      (fun i=>decide ((D i).rawVote (b i) (c i) n ω)):=by
    funext i
    cases c i
    · simp only [Bool.false_eq_true,ite_false,wireBits,E,mem_ofPred_eq,decide_eq_true_eq]
      exact Bool.decide_congr ((D i).vote_rewrite (b i) false n ω).symm
    · simp only [ite_true,wireBits,E,mem_ofPred_eq]
      exact Bool.decide_congr ((D i).vote_rewrite (b i) true n ω).symm
  exact eq ▸ Iff.rfl

#print axioms mixed_prices_from_open
end
end KiwiLean.R404.Triangular.Drive.BankDual.Frame

