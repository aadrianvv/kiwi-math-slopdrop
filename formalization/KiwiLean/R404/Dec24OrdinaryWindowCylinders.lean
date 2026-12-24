import KiwiLean.R404.Dec24NolinCyclicSignature
import KiwiLean.R404.Dec24NolinRectangleTrim
import KiwiLean.R404.TriangularCylinderHarris
import KiwiLean.R404.TriangularReservoirScale
/-! Ordinary published crossing probabilities here really are finite-cylinder
events rather than outer probabilities. In the round event the six arbitrary
witness supports may initially be infinite: intersect each one with the
physical outer disk plus exactly one lattice step. No annular boundary
regularity or choice of a particular simple path is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set ProbabilityTheory MeasureTheory
private theorem round_transfer {R u v:ℝ}{z:PhysicalPlane} (rp:0<R) (uv:u≤v) {ω ν:Config}
    (eq:EqOn ω ν (locatedDisk R z (v+R⁻¹))) :
    ω∈mixedRound R z u v → ν∈mixedRound R z u v := by
  rintro ⟨col,V,a,b,dis,color,pass⟩
  let D:=locatedDisk R z (v+R⁻¹)
  have e:0≤R⁻¹:=inv_nonneg.mpr rp.le
  refine ⟨col,fun i=>V i∩D,a,b,fun i j ne=>(dis ne).mono inter_subset_left inter_subset_left,
    fun i x hx=> (eq hx.2).symm.trans (color i x hx.1),?_⟩
  intro i
  obtain ⟨a,x,y,b,aV,bV,low,high,ax,yb,path⟩:=pass i
  have inside (h:Site)(lt:dist (scaledEquilateral R h) z<v) : h∈D:=by
    change dist (scaledEquilateral R h) z≤v+R⁻¹
    linarith only [lt,e]
  have aa:a∈D:=by
    change dist (scaledEquilateral R a) z≤v+R⁻¹
    linarith only [low,uv,e]
  have out:dist (scaledEquilateral R y) z<v:=path.target_mem.2.2
  have bb:b∈D:=by
    change dist (scaledEquilateral R b) z≤v+R⁻¹
    linarith only [out,adjacent_dist_scaledEquilateral_le rp z yb]
  refine ⟨a,x,y,b,⟨aV,aa⟩,⟨bV,bb⟩,low,high,ax,yb,path.mono ?_⟩
  intro h coeff
  exact ⟨⟨coeff.1,inside h coeff.2.2⟩,coeff.2⟩

theorem measurable_mixedRound {R u v:ℝ}(rp:0<R)(uv:u≤v)(z:PhysicalPlane) :
    MeasurableSet (mixedRound R z u v) := by
  apply ReadsColors.measurableSet (S:=locatedDisk R z (v+R⁻¹)) _ (finite_locatedDisk rp z _)
  intro ω ν eq
  exact ⟨round_transfer rp uv eq,round_transfer rp uv eq.symm⟩

theorem measurable_cyclicArmEvent (free:Bool) (c:Site)(r t:ℕ)(s:Fin 6→Bool) :
    MeasurableSet (cyclicArmEvent free c r t s) := by
  apply ReadsColors.measurableSet (S:=boxAround c t) _ (finite_boxAround c t)
  intro ω ν eq
  have mono {f g:Config}(h:EqOn f g (boxAround c t)) :
      f∈cyclicArmEvent free c r t s → g∈cyclicArmEvent free c r t s := by
    rintro ⟨V,P,dis,distinct,ord,k,col⟩
    refine ⟨V,P,dis,distinct,ord,k,?_⟩
    intro i u mem
    have hu:u∈boxAround c t:=mem.2.2.le
    exact (h hu).symm.trans (col i u mem)
  exact ⟨mono eq,mono eq.symm⟩

theorem measurable_relaxedHorizontal (x y:ℤ)(w h:ℕ) : MeasurableSet (relaxedHorizontal x y w h) := by
  let S:= Icc x (x+(w:ℤ)) ×ˢ Icc y (y+(h:ℤ))
  apply ReadsColors.measurableSet (S:=S) _ ((finite_Icc _ _).prod (finite_Icc _ _))
  intro ω ν eq
  have transfer {f g:Config}(H:EqOn f g S): f∈relaxedHorizontal x y w h → g∈relaxedHorizontal x y w h := by
    rintro ⟨l,r,lx,rx,ly,ry,edge|⟨a,b,ea,eb,path⟩⟩
    · exact ⟨l,r,lx,rx,ly,ry,Or.inl edge⟩
    · refine ⟨l,r,lx,rx,ly,ry,Or.inr ⟨a,b,ea,eb,path.mono ?_⟩⟩
      rintro s ⟨opened,box⟩
      have inside:s∈S:=⟨⟨box.1.le,box.2.1.le⟩,⟨box.2.2.1.le,box.2.2.2.le⟩⟩
      exact ⟨(H inside).symm.trans opened,box⟩
  exact ⟨transfer eq,transfer eq.symm⟩
#print axioms measurable_mixedRound
#print axioms measurable_cyclicArmEvent
#print axioms measurable_relaxedHorizontal
end KiwiLean.R404.Triangular.OrdinaryArms
