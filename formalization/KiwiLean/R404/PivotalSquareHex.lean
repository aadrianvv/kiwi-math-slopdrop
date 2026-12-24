import KiwiLean.R404.PivotalSquare

/-! # The four sides of a charted domain satisfy Hex

Endpoints in this lemma are arbitrary boundary contacts of closed
tiles. The side intervals may be trimmed or expanded within one turn. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Set Filter Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.SquareDuality
open scoped Topology unitInterval

variable {V A B : Set Site} {D : Pointed V}

def straddles (D : Pointed V) (A : Set Site) (a b c d : ℝ) : Prop :=
  ∃ x y : Site, Walk A x y ∧
    (∃ t ∈ Icc a b, D.edge t ∈ tile x) ∧ (∃ t ∈ Icc c d, D.edge t ∈ tile y)

theorem straddles_of_touches {f : board → ℂ} (cont : Continuous f)
    {a b c d : ℝ} {left right : Set board}
    (l : MapsTo f left (D.edge '' Icc a b)) (r : MapsTo f right (D.edge '' Icc c d))
    (cross : touches (f ⁻¹' unionTiles A) left right) : straddles D A a b c d := by
  obtain ⟨K,_,conn,cover,⟨u,hu,lu⟩,⟨v,hv,rv⟩⟩ := cross
  obtain ⟨x,hx,hit⟩ := mem_union.mp (show f u ∈ unionTiles A from cover hu)
  obtain ⟨y,hy,endHit⟩ := mem_union.mp (show f v ∈ unionTiles A from cover hv)
  obtain ⟨s,hs,eq⟩ := l lu
  obtain ⟨t,ht,eq'⟩ := r rv
  refine ⟨x,y,gather (conn.image _ cont.continuousOn) ?_ hx hy
    ⟨_,mem_image_of_mem _ hu,hit⟩ ⟨_,mem_image_of_mem _ hv,endHit⟩,
    ⟨s,hs,eq.symm ▸ hit⟩,⟨t,ht,eq'.symm ▸ endHit⟩⟩
  rintro _ ⟨w,hw,rfl⟩
  exact cover hw

open Square

theorem chart_hex (D : Pointed V) (cover : V ⊆ A ∪ B) {a b c d : ℝ}
    (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) (da : d ≤ a+2*π) :
    straddles D A a b c d ∨ straddles D B b c d (a+2*π) := by
  have cont := draw_cont D a b c d
  have serve (u : board) : draw D a b c d u ∈ unionTiles A ∨ draw D a b c d u ∈ unionTiles B := by
    have mem := D.toDiskMap.map_closure (canvas_bound D a b c d u)
    rw [closure_tiles] at mem
    obtain ⟨x,hx,hit⟩ := mem_union.mp mem
    rcases cover hx with left|right
    · exact Or.inl (mem_union.mpr ⟨x,left,hit⟩)
    exact Or.inr (mem_union.mpr ⟨x,right,hit⟩)
  rcases closed_square_hex ((closed_all A).preimage cont) ((closed_all B).preimage cont)
    serve with p|q
  · exact Or.inl (straddles_of_touches cont (fun _ => draw_left D a b c d ab)
      (fun _ => draw_right D a b c d cd) p)
  obtain ⟨K,k,conn,cov,first,last⟩ := q
  exact Or.inr (straddles_of_touches cont (fun _ => draw_top D a b c d bc)
    (fun _ => draw_bottom D a b c d da) ⟨K,k,conn,cov,last,first⟩)

#print axioms chart_hex
end KiwiLean.R404.Triangular.PivotalAngle
