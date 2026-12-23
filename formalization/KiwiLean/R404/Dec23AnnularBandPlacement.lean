import KiwiLean.R404.Dec23AnnularSitePlacement
import KiwiLean.R404.Dec23PhysicalDepthGrids
import KiwiLean.R404.Dec23SimultaneousAnnularWindow
/-! Place the actual grids and the macroscopic gates on the integer board,
including sites at zero distance from a boundary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.ArmMenger
open Set Pivotal RectPivotal GPSLocal
open scoped Classical

structure MeetsBoard (Q:ShellQuery) (v:Board Q.center Q.outer){d h:ℕ}(G:DepthGrids d h):Prop where
  small:2*geomGrid (geomGrid 3 G.N) G.M≤Q.outer
  room:0<G.N→boxAround v.val (geomGrid 3 G.N)⊆boxAround Q.center Q.outer∩(boxAround Q.center (Q.inner-1))ᶜ
  apart:0<G.N→Disjoint (boxAround v.val (geomGrid 3 G.N)) (boxAround Q.center Q.inner∪{y|latticeDist Q.center y=Q.outer})
  ports:0<G.M→Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) (innerPort Q.center Q.inner)
  far:0<G.M→Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) (boxAround Q.center Q.inner) ∨
       Disjoint (boxAround v.val (geomGrid (geomGrid 3 G.N) G.M)) {y|latticeDist Q.center y=Q.outer}

theorem depth_le_corner {c x:Site}{r:ℕ}(inside:r≤latticeDist c x):
    latticeDist c x - r≤cornerGap c x r:=by
  rcases radial_depth_is_coordinate inside with f|s
  · rw [f];exact le_max_left _ _
  · rw [s];exact le_max_right _ _

theorem inner_band_board (Q:ShellQuery) (v:Board Q.center Q.outer) (d:ℕ) (defd:d=latticeDist Q.center v.val)
    (wide:64*Q.inner≤Q.outer) (wall:Q.inner≤d) (near:d≤2*Q.inner)
    (G:DepthGrids (d-Q.inner) (cornerGap Q.center v.val Q.inner)):
    MeetsBoard Q v G ∧ d+geomGrid (geomGrid 3 G.N) G.M<8*Q.inner:=by
  let a:=geomGrid 3 G.N
  let b:=geomGrid a G.M
  let h:=cornerGap Q.center v.val Q.inner
  have a3:3≤a:=(show geomGrid 3 0≤geomGrid 3 G.N from (geomGrid_strict (by decide:0<3)).monotone (Nat.zero_le _))
  have az:a≤b:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hr:h≤Q.inner:=cornerGap_at_most_inner_radius (by simpa only [←defd] using near)
  have b0:b≤max 3 ((h+1)/8):=G.outerBound
  have r1:=Q.pos
  have ds:2*b≤Q.outer:=by omega
  have bul(n:0<G.N):Q.inner+a<latticeDist Q.center v.val ∧ latticeDist Q.center v.val+a<Q.outer:=by
    have d1:8*a≤d-Q.inner+1:=G.nonzeroLocal n
    omega
  have edge(m:0<G.M):b<latticeDist Q.center v.val ∧ b<h ∧ latticeDist Q.center v.val+b<Q.outer:=by
    have e:8*b≤h+1:=G.nonzeroOuter m;omega
  refine ⟨⟨ds,fun n=>(bulk_site_placement (bul n).1 (bul n).2).1,
    fun n=>(bulk_site_placement (bul n).1 (bul n).2).2,?_,?_⟩,?_⟩
  · intro m
    exact (inner_site_placement (edge m).1 (edge m).2.1 (edge m).2.2).1
  · intro m
    exact Or.inr (inner_site_placement (edge m).1 (edge m).2.1 (edge m).2.2).2
  · change d+b<8*Q.inner;omega

theorem outer_band_board (Q:ShellQuery) (v:Board Q.center Q.outer) (d:ℕ) (defd:d=latticeDist Q.center v.val)
    (wide:64*Q.inner≤Q.outer) (near:Q.outer≤3*d) (G:DepthGrids (Q.outer-d) Q.outer):
    MeetsBoard Q v G ∧ Q.inner≤Q.outer/8 ∧ Q.outer/8+geomGrid (geomGrid 3 G.N) G.M<d:=by
  let a:=geomGrid 3 G.N
  let b:=geomGrid a G.M
  have a3:3≤a:=(show geomGrid 3 0≤geomGrid 3 G.N from (geomGrid_strict (by decide:0<3)).monotone (Nat.zero_le _))
  have az:a≤b:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have r1:=Q.pos
  have dt:d≤Q.outer:=defd.trans_le (show latticeDist Q.center v.val≤Q.outer from v.property)
  have b0:b≤max 3 ((Q.outer+1)/8):=G.outerBound
  have ds:2*b≤Q.outer:=by omega
  have edge:Q.inner+b<latticeDist Q.center v.val:=by omega
  have bul(n:0<G.N):Q.inner+a<latticeDist Q.center v.val ∧ latticeDist Q.center v.val+a<Q.outer:=by
    have loc:8*a≤Q.outer-d+1:=G.nonzeroLocal n
    omega
  refine ⟨⟨ds,fun n=>(bulk_site_placement (bul n).1 (bul n).2).1,
    fun n=>(bulk_site_placement (bul n).1 (bul n).2).2,
    fun _=>(outer_site_placement edge).1,fun _=>Or.inl (outer_site_placement edge).2⟩,?_,?_⟩
  · omega
  · change Q.outer/8+b<d;omega

theorem middle_band_board (Q:ShellQuery) (v:Board Q.center Q.outer) (d:ℕ) (defd:d=latticeDist Q.center v.val)
    (nonmic:16≤d) (away:2*Q.inner<d) (outside:3*d<Q.outer) (G:DepthGrids d d):
    MeetsBoard Q v G ∧ Q.inner≤d/2 ∧ d/2+geomGrid (geomGrid 3 G.N) G.M<d ∧
      d+geomGrid (geomGrid 3 G.N) G.M<2*d+1 ∧ 2*d+1≤Q.outer:=by
  let a:=geomGrid 3 G.N
  let b:=geomGrid a G.M
  have az:a≤b:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have b0:b≤max 3 ((d+1)/8):=G.outerBound
  have ds:2*b≤Q.outer:=by omega
  have edge:Q.inner+b<latticeDist Q.center v.val:=by omega
  have l:Q.inner+a<latticeDist Q.center v.val:=by omega
  have u:latticeDist Q.center v.val+a<Q.outer:=by omega
  refine ⟨⟨ds,fun _=>(bulk_site_placement l u).1,fun _=>(bulk_site_placement l u).2,
    fun _=>(outer_site_placement edge).1,fun _=>Or.inl (outer_site_placement edge).2⟩,?_,?_,?_,?_⟩
  · omega
  · change d/2+b<d;omega
  · change d+b<2*d+1;omega
  · omega

#print axioms inner_band_board
#print axioms outer_band_board
#print axioms middle_band_board
end KiwiLean.R404.Triangular.ArmMenger