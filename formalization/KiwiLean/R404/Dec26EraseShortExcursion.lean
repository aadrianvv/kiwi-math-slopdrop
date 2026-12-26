import KiwiLean.R404.Dec26ExteriorWiredGauge

/-! Any short true excursion, including one crossing a genuine exterior
corner, can be erased algebraically without pricing any colour: replacing
it by a collar-only path leaves its two-tip signed winding unchanged.
A small patch need not be contained in the original board, and no
piecewise smooth boundary approximation is involved. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

private theorem free_axis (a b l u:ℤ)(width:u-l<b-a)(ab:a≤b):
    ∃v∈Icc a b, v∉Icc l u:=by
  by_cases left:a∈Icc l u
  · exact ⟨b,⟨ab,le_rfl⟩,fun h=>by have v:=left.1;have w:=h.2;omega⟩
  exact ⟨a,⟨le_rfl,ab⟩,left⟩

/-- Two arbitrary surviving sites in a rectangular board remain
connected after deleting a strictly shorter rectangle in both axes.
The deleted region is allowed to meet one or two consecutive sides. -/
theorem room_minus_patch_connected (D P:Rect)(smallX:P.xhi-P.xlo<D.xhi-D.xlo)
    (smallY:P.yhi-P.ylo<D.yhi-D.ylo) {a b:Site}(ma:a∈D.sites \ P.sites)(mb:b∈D.sites \ P.sites):
    Walk (D.sites \ P.sites) a b:=by
  let X:=Icc D.xlo D.xhi
  let Y:=Icc D.ylo D.yhi
  let J:=Icc P.xlo P.xhi
  let K:=Icc P.ylo P.yhi
  obtain ⟨s,sx,sj⟩:=free_axis D.xlo D.xhi P.xlo P.xhi smallX (ma.1.1.trans ma.1.2.1)
  obtain ⟨t,ty,tk⟩:=free_axis D.ylo D.yhi P.ylo P.yhi smallY (ma.1.2.2.1.trans ma.1.2.2.2)
  have row {u v w:ℤ}(cols:w∈Y \ K)(first:u∈X)(last:v∈X):
      Walk (D.sites \ P.sites) (u,w) (v,w):=by
    apply (walk_integer_row cols first last).mono
    intro z h
    exact ⟨⟨h.1.1,h.1.2,h.2.1⟩,fun p=>h.2.2 p.2.2⟩
  have col {u v w:ℤ}(cols:u∈X \ J)(first:v∈Y)(last:w∈Y):
      Walk (D.sites \ P.sites) (u,v) (u,w):=by
    apply (walk_integer_column cols first last).mono
    intro z h
    exact ⟨⟨h.1.1.1,h.1.1.2,h.2⟩,fun p=>h.1.2 ⟨p.1,p.2.1⟩⟩
  have reach {z:Site}(inD:z∈D.sites \ P.sites):Walk (D.sites \ P.sites) z (s,t):=by
    have ux:z.1∈X:=⟨inD.1.1,inD.1.2.1⟩
    have uy:z.2∈Y:=inD.1.2.2
    by_cases west:z.1∈J
    · have off:z.2∉K:=fun v=>inD.2 ⟨west.1,west.2,v⟩
      exact (row ⟨uy,off⟩ ux sx).trans (col ⟨sx,sj⟩ uy ty)
    exact (col ⟨ux,west⟩ uy ty).trans (row ⟨ty,tk⟩ ux sx)
  exact (reach ma).trans (reach mb).symm

theorem erase_short_excursion (D B:Rect)(smallX:B.xhi-B.xlo<D.xhi-D.xlo)
    (smallY:B.yhi-B.ylo<D.yhi-D.ylo){x y a b:Site}(hx:x∈D.sites \ B.sites)(hy:y∈D.sites \ B.sites)
    (start:a∈(D.grow 1).sites \ D.sites)(finish:b∈(D.grow 1).sites \ D.sites)
    (p:latticeWalkGraph.Walk a b)(short:∀z∈p.support,z∈((D.grow 1).sites \ D.sites)∪B.sites):
    ∃q:latticeWalkGraph.Walk a b,(∀z∈q.support,z∈(D.grow 1).sites \ D.sites) ∧
      differenceScan p x y=differenceScan q x y:=by
  let C:=(D.grow 1).sites \ D.sites
  let S:=C∪B.sites
  let U:=D.sites \ B.sites
  have connect:Walk U x y:=room_minus_patch_connected D B smallX smallY hx hy
  have off:Disjoint U S:=disjoint_left.mpr fun _ h q=>q.elim (fun v=>v.2 h.1) h.2
  obtain ⟨g,hs⟩:=exists_potential_if_no_differential_winding_walk S x y
    (fun _ q h=>winding_vanishes_off_connector connect off q h)
  obtain ⟨q,ins⟩:=graph_path_of_walk (whole_collar_connected D (hx.1.1.trans hx.1.2.1)
    (hx.1.2.2.1.trans hx.1.2.2.2) start finish)
  exact ⟨q,ins,(differential_from_edge_potential S x y g hs p short).trans
    (differential_from_edge_potential S x y g hs q (fun z hz=>Or.inl (ins z hz))).symm⟩

#print axioms erase_short_excursion
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
