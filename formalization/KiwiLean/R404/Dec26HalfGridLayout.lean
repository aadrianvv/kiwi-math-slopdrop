import KiwiLean.R404.Dec26CommonHalfGrid
import KiwiLean.R404.Dec26ActualSharpRead
import KiwiLean.R404.Dec26DeepTerminals
/-! Construction of the actual two-tip-free layout, rather than a putative
finite network with arbitrary curtains. The retained chart type is the one
fixed at scale one. No marked terminal is assumed to avoid the outer wall. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem clear_half_at_scale (K m:ℕ)(x y:Site){n:ℕ}(np:0<n)(j:halfIndices K m x y):
    3*(2*(n*m))<latticeDist (magnify n (halfCenter K m x y j)) (magnify n x) ∧
    3*(2*(n*m))<latticeDist (magnify n (halfCenter K m x y j)) (magnify n y):=by
  obtain ⟨px,py⟩:=half_tip_clear j
  rw [dist_scaled,dist_scaled,show 3*(2*(n*m))=n*(3*(2*m)) by ring]
  exact ⟨Nat.mul_lt_mul_of_pos_left px np,Nat.mul_lt_mul_of_pos_left py np⟩

theorem anchors_not_in_charts {ρ:Type*}(cent:ρ→Site)(x y:Site){d:ℕ}
    (clear:∀j,3*d<latticeDist (cent j) x ∧ 3*d<latticeDist (cent j) y):
    ∀j,x∉(Rect.box (cent j) (2*d)).sites ∧ y∉(Rect.box (cent j) (2*d)).sites:=by
  intro j
  have large:=clear j
  rw [Rect.box_sites]
  exact ⟨fun (q:latticeDist _ _≤2*d)=>by omega,fun (q:latticeDist _ _≤2*d)=>by omega⟩

theorem anchors_not_in_gates {ρ:Type*}(cent:ρ→Site)(x y:Site){N d r H:ℕ}
    (clear:∀j,3*d<latticeDist (cent j) x ∧ 3*d<latticeDist (cent j) y)
    (bounds:∀j:Fin N,j.val*r≤4*d)(span:H≤d):
    ∀i:Port ρ N,x∉(Rect.box (vertexCenter cent d r i) H).sites ∧
      y∉(Rect.box (vertexCenter cent d r i) H).sites:=by
  intro i
  have old:=clear i.1
  have radial:latticeDist (cent i.1) (vertexCenter cent d r i)=2*d:=centers_on_face bounds _ i.2.2
  have tx:=latticeDist_triangle (cent i.1) (vertexCenter cent d r i) x
  have ty:=latticeDist_triangle (cent i.1) (vertexCenter cent d r i) y
  rw [Rect.box_sites]
  exact ⟨fun (q:latticeDist _ _≤H)=>by omega,fun (q:latticeDist _ _≤H)=>by omega⟩

theorem aligned_scaled (D:Rect)(m n:ℕ)(al:aligned D m):aligned (Frame.scaleRect D n) (n*m):=by
  have each (z:ℤ)(w:∃i:ℤ,z=2*i*m):∃i:ℤ,z*n=2*i*(↑(n*m):ℤ):=by
    obtain ⟨i,rfl⟩:=w
    exact ⟨i,by push_cast;ring⟩
  exact ⟨each _ al.1,each _ al.2.1,each _ al.2.2.1,each _ al.2.2.2⟩

theorem half_grid_layout {K m n N r h k b R:ℕ}(D P Q:Rect)(x y:Site)
    (np:0<n)(mp:0<m)(al:aligned D m)(trans:h+2<n*m)
    (mesh:0<N ∧ 0<r ∧ 4*(2*(n*m))<N*r ∧ (∀i:Fin N,i.val*r≤4*(2*(n*m))) ∧
      r≤h+1 ∧ r+(h+2)+b≤2*(n*m) ∧ r+(h+1)+1<2*(n*m))
    (span:4*(↑(2*(n*m)):ℤ)<(Frame.scaleRect D n).xhi-(Frame.scaleRect D n).xlo ∧
      4*(↑(2*(n*m)):ℤ)<(Frame.scaleRect D n).yhi-(Frame.scaleRect D n).ylo)
    (port:(Frame.scaleRect P n).inside (Frame.scaleRect D n) ∧ (Frame.scaleRect Q n).inside (Frame.scaleRect D n))
    (tips:magnify n x∈core (Frame.scaleRect D n) (Frame.scaleRect P n) k ∧
      magnify n y∈core (Frame.scaleRect D n) (Frame.scaleRect Q n) k)
    (deep:(Rect.box (magnify n x) (4*(2*(n*m)))).sites⊆
        core (Frame.scaleRect D n) (Frame.scaleRect P n) (hardWidth k r h (2*(n*m))) ∧
      (Rect.box (magnify n y) (4*(2*(n*m)))).sites⊆
        core (Frame.scaleRect D n) (Frame.scaleRect Q n) (hardWidth k r h (2*(n*m))))
    (apt:hardWidth k r h (2*(n*m))<R)
    (off:Disjoint (core (Frame.scaleRect D n) (Frame.scaleRect P n) (hardWidth k r h (2*(n*m))))
      (core (Frame.scaleRect D n) (Frame.scaleRect Q n) (hardWidth k r h (2*(n*m)))))
    (noedge:∀a∈core (Frame.scaleRect D n) (Frame.scaleRect P n) (hardWidth k r h (2*(n*m))),
      ∀b'∈core (Frame.scaleRect D n) (Frame.scaleRect Q n) (hardWidth k r h (2*(n*m))),¬adjacent a b')
    (extent:∀z∈((Frame.scaleRect D n).grow 1).sites,latticeDist (halfShift (n*m)) z≤K*(2*(n*m))):
    Layout (Frame.scaleRect D n) (Frame.scaleRect P n) (Frame.scaleRect Q n)
      (fun j=>magnify n (halfCenter K m x y j)) (magnify n x) (magnify n y) N (2*(n*m)) r h k b R:=by
  obtain ⟨pos,rp,along,bounds,low,high,small⟩:=mesh
  have clear:=clear_half_at_scale K m x y np
  refine ⟨⟨pos,Nat.mul_pos (by decide:0<2) (Nat.mul_pos np mp),rp⟩,
    ⟨along,low,high,small⟩,span,port,tips,deep,apt,off,noedge,?_,?_,
    anchors_not_in_charts _ _ _ clear,anchors_not_in_gates _ _ _ clear bounds (by omega)⟩
  · intro j
    change Transverse _ (magnify n (halfGrid m j.val)) _ _
    rw [←half_scaled]
    exact half_grid_transverse _ _ _ trans (aligned_scaled _ _ _ al) j.val
  intro z mem away1 away2
  exact common_grid_cover np mp (extent z mem) ⟨away1,away2⟩

#print axioms half_grid_layout
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
