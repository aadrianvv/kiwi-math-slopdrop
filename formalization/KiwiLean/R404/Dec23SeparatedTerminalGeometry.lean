import KiwiLean.R404.Dec23TerminalCellArea
import KiwiLean.R404.Dec23CartesianTerminalGrid
import KiwiLean.R404.Dec23UnqualifiedAreaReads
import KiwiLean.R404.Dec23FrameRimCertification
/-! Honest mesoscopic guards. A finite ordinary two-terminal query
sandwiches the actual physical diameter at an additive four tile radii.
The macroscopic cutoff is fixed before the finer old-arm mesh so
uniform-integrability constants never blow up with that mesh. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal TerminalArea
open scoped ENNReal symmDiff Classical
variable {ι:Type*} [Fintype ι]

def separatedTerminalPairs (cells:Finset ι)(o:ι→PhysicalPlane)(d:ℝ):Finset (ι×ι):=
  (cells.product cells).filter fun q=>d≤dist (o q.1) (o q.2)

theorem true_guard_diameter (U:Set Site)(x:Site)(Q:ι→Set Site)(o:ι→PhysicalPlane)(cells:Finset ι){d e:ℝ}
    (radius:∀i∈cells,∀z∈Q i,dist (equilateral z) (o i)≤e)
    (cover:∀z∈sitePiece U x,∃i∈cells,z∈Q i):
    (separatedHit (terminalSignature U Q) (separatedTerminalPairs cells o d) x → pieceSpans U x (d-2*e)) ∧
    (pieceSpans U x (d+2*e) → separatedHit (terminalSignature U Q) (separatedTerminalPairs cells o d) x):=by
  constructor
  · rintro ⟨⟨j,l⟩,q,lo,hi⟩
    obtain ⟨both,gap⟩:=Finset.mem_filter.mp q
    obtain ⟨jc,lc⟩:=Finset.mem_product.mp both
    obtain ⟨a,ma,qa⟩:=mem_terminalSignature.mp lo
    obtain ⟨b,mb,qb⟩:=mem_terminalSignature.mp hi
    have X:=radius j jc a qa
    have Y:=radius l lc b qb
    rw [dist_comm (equilateral a)] at X
    exact ⟨a,ma,b,mb,by linarith only [gap,X,Y,dist_triangle (o j) (equilateral a) (o l),dist_triangle (equilateral a) (equilateral b) (o l)]⟩
  · rintro ⟨a,ma,b,mb,gap⟩
    obtain ⟨j,jc,ja⟩:=cover a ma
    obtain ⟨l,lc,lb⟩:=cover b mb
    refine ⟨(j,l),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨jc,lc⟩,?_⟩,
      mem_terminalSignature.mpr ⟨a,ma,ja⟩,mem_terminalSignature.mpr ⟨b,mb,lb⟩⟩
    have A:=radius j jc a ja
    have B:=radius l lc b lb
    rw [dist_comm (equilateral b)] at B
    change d≤dist (o j) (o l)
    linarith only [A,B,gap,dist_triangle (equilateral a) (o j) (equilateral b),dist_triangle (o j) (o l) (equilateral b)]

theorem tile_center_distance {z:Site}{o:PhysicalPlane}{e:ℝ}(ep:0<e)(inside:z∈cartesianHalfOpen o e):
    dist (equilateral z) o≤2*e:=by
  have H (i:Fin 2):((equilateral z) i-o i)^2≤e^2:=by
    have A:|(equilateral z) i-o i|≤e:=abs_le.mpr ⟨by linarith only [(inside i).1],by linarith only [(inside i).2]⟩
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) A 2
  have E:dist (equilateral z) o^2=((equilateral z) 0-o 0)^2+((equilateral z) 1-o 1)^2:=by
    rw [dist_eq_norm,PiLp.norm_sq_eq_of_L2,Fin.sum_univ_two]
    simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  by_contra! L
  have sq:=(pow_le_pow_left₀ (by positivity:0≤2*e) L.le 2)
  nlinarith only [H 0,H 1,E,sq,sq_pos_of_pos ep]

theorem root_arm_qualifies_diameter (ω:Config)(z:Site){frame:Set Site}{L:ℕ}{d:ℝ}
    (large:ω∈fullPlaneArm z L)(window:sitePiece (openSites ω∩frame) z=sitePiece (openSites ω) z)
    (fine:2*d≤(L:ℝ)):pieceSpans (openSites ω∩frame) z d:=by
  obtain ⟨y,far,path⟩:=large
  change Walk (openSites ω) z y at path
  have self:z∈sitePiece (openSites ω) z:=Walk.refl path.1
  have loc:(latticeDist z y:ℝ)≤2*dist (equilateral z) (equilateral y):=by
    rw [dist_comm (equilateral z),dist_eq_norm,←equilateral_sub_eq]
    exact latticeRadius_le_twice_euclidean (y-z)
  refine ⟨z,window.symm ▸ self,y,window.symm ▸ path,?_⟩
  have H:(L:ℝ)≤(latticeDist z y:ℝ):=by exact_mod_cast far
  linarith only [loc,H,fine]

/-- A positive-thickness exterior gate may include all sites outside a
large box. Consequently an empty gate is observable from ordinary geometric
terminal supports, not from continuity of hits of a microscopic rim. -/
theorem finite_arm_misses_outer_gate (ω:Config){center z:Site}{m D:ℕ}(root:latticeDist center z≤D)
    (stop:ω∉fullPlaneArm z m){F E:Set Site}(exterior:∀w∈E,D+m≤latticeDist center w):
    Disjoint (sitePiece (openSites ω∩F) z) E:=by
  apply Set.disjoint_left.mpr
  intro w path ext
  have d:=latticeDist_triangle center z w
  have b:=exterior w ext
  exact stop ⟨w,by omega,path.mono inter_subset_left⟩

#print axioms true_guard_diameter
#print axioms root_arm_qualifies_diameter
#print axioms finite_arm_misses_outer_gate
end KiwiLean.R404.Triangular.RecordCross
end
