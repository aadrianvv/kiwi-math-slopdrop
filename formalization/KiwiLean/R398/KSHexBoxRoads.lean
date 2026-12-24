import KiwiLean.R398.KSHexRoads

/-!
# Disjoint interior and offset probes in physical space

For the auxiliary route we can lift the whole domain frontier,
irrespective of where the near probe is centered. The four-step
buffer in the outer box keeps their edge supports separated.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex

open Set KiwiLean.R404.Triangular Metric Real Cardy Boundary
open scoped Classical
noncomputable section

variable {V S : Set Site} {p q : Site} {m n : Mid}
variable {a b : ℕ} {c : Site}

theorem box_step (hp : p ∈ boxAround c a) (e : p=q ∨ adjacent p q) :
    q ∈ boxAround c (a+1) := by
  rcases e with rfl|e
  · exact (show latticeDist c p ≤ a from hp).trans (Nat.le_succ _)
  exact (latticeDist_triangle c p q).trans (Nat.add_le_add hp (adjacent_latticeDist_le_one e))

theorem Touches.boundary (D : Pointed V) {v : Vertex V} (tch : Touches v p)
    (inside : v ∈ rim V (shadow V (Set.range D.edge))) (space : boxAround c (b+4) ⊆ V) :
    p ∉ boxAround c (b+1) := by
  intro small
  obtain ⟨x,⟨_,z,⟨t,rfl⟩,hit⟩,e⟩ := tch.rim_neighbor inside
  have far := (show D.edge t ∈ unionTiles V ∩ unionTiles Vᶜ by
    rw [← frontier_tiles];exact D.edge_mem t).2
  obtain ⟨y,off,hy⟩ := mem_union.mp far
  have xclose := box_step (q := x) small (e.imp Eq.symm adjacent_symm)
  have yclose : latticeDist c y ≤ b+3 := box_step xclose (touching hit hy)
  exact off (space (yclose.trans (Nat.le_succ _)))

theorem boundary_probe (D : Pointed V) (hm : Active V m) (hn : Active V n)
    (left : point m ∈ Set.range D.edge) (right : point n ∈ Set.range D.edge) :
    ∃ Q : Probe (graph V) (middleVertex hm) (middleVertex hn),
      Q.sites ⊆ rim V (shadow V (Set.range D.edge)) := by
  have sub : Set.range D.edge ⊆ closure (tileRegion V) := by
    rintro z ⟨t,rfl⟩
    exact frontier_subset_closure (D.edge_mem t)
  exact shadow_probe hm hn sub (isPreconnected_range D.edge_cont) left right

theorem interior_roads {j k : Mid} (D : Pointed V)
    (hj : Active V j) (hk : Active V k) (hm : Active V m) (hn : Active V n)
    (first : point j ∈ Set.range D.edge) (second : point k ∈ Set.range D.edge)
    {w : ℂ} {l d : ℝ} (lp : 2 ≤ l) (wide : 4096*l ≤ d) (room : ball w d ⊆ tileRegion V)
    (left : dist (point m) w ≤ l) (right : dist (point n) w ≤ l) :
    ∃ (P : Probe (graph V) (middleVertex hm) (middleVertex hn)) (c : Site) (a b : ℕ),
      20 ≤ a ∧ a ≤ b ∧ (a:ℝ)/(b:ℝ) ≤ 4096*(l/d) ∧
      Roads P.sites (middleVertex hj) (middleVertex hk)
        (fun x => x ∈ boxAround c a) (fun x => x ∉ boxAround c b) := by
  obtain ⟨P,c,a,b,ap,ab,ratio,near,space⟩ := interior_probe hm hn lp wide room left right
  obtain ⟨Q,far⟩ := boundary_probe D hj hk first second
  refine ⟨P,c,a,b,ap,ab,ratio,roads_of_probes Q (U := boxAround c (b+1))
    (fun v hv x _ => near v hv x) (fun v hv _ _ tch => tch.boundary D (far hv) space) ?_ ?_⟩
  · exact fun x hx => (show latticeDist c x ≤ a from hx).trans (ab.trans (Nat.le_succ _))
  exact fun _ _ yes _ _ e => box_step (not_not.mp yes) e

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS.Hex
