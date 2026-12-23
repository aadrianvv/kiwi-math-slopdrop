import KiwiLean.R412.OptimumGuess
import KiwiLean.R412.GuessCode

/-! The row-major input alphabet need not be the original vertex type.
Transport the actual unrestricted real optimum and the actual integer
output certificate back through any source relabelling. -/
set_option autoImplicit false
namespace KiwiLean.R412.Routing
open Markers
variable {X Y V E Z A:Type} {G:SimpleGraph X} {J:SimpleGraph Y}

private theorem distance_under_hom (e:G→g J) {x y:X} (h:G.Reachable x y) :
    J.dist (e x) (e y)≤G.dist x y := by
  obtain ⟨w,hw⟩:=h.exists_walk_length_eq_dist
  exact (SimpleGraph.dist_le (w.map e)).trans_eq ((SimpleGraph.Walk.length_map e w).trans hw)

theorem graph_distance_relabel (e:G≃g J) (conn:G.Connected) (x y:X):
    gd G x y=gd J (e x) (e y):=by
  have f:=distance_under_hom e.toHom (conn x y)
  have g:=distance_under_hom e.symm.toHom ((conn x y).map e.toHom)
  change J.dist (e x) (e y)≤G.dist x y at f
  change G.dist (e.symm (e x)) (e.symm (e y))≤J.dist (e x) (e y) at g
  rw [e.symm_apply_apply,e.symm_apply_apply] at g
  exact congrArg (fun a:ℕ=>(a:ℝ)) (le_antisymm g f)

theorem weighted_admits_isometric (H:Diagram V E) (i:X↪Y) (dist:∀x y,gd G x y=gd J (i x) (i y))
    {c:ℝ} (h:H.Admits J c):H.Admits G c:=by
  obtain ⟨T,fin,S,w,send,r,hr,hw,b⟩:=h
  refine ⟨T,fin,S,w,i.trans send,r,hr,hw,?_⟩
  intro x y;rw [dist];exact b (i x) (i y)

theorem weighted_optimum_relabel (H:Diagram V E) (e:G≃g J) (conn:G.Connected) :
    H.optimum G=H.optimum J := by
  apply congrArg sInf
  ext c
  have D:=graph_distance_relabel e conn
  constructor
  · intro h
    apply weighted_admits_isometric H e.symm.toEquiv.toEmbedding _ h
    intro x y
    have d:gd G (e.symm x) (e.symm y)=gd J (e (e.symm x)) (e (e.symm y)):=D _ _
    rw [e.apply_symm_apply,e.apply_symm_apply] at d
    exact d.symm
  exact fun h=>weighted_admits_isometric H e.toEquiv.toEmbedding D h

theorem integer_certificate_relabel (H:Diagram V E) (e:G≃g J) (conn:G.Connected)
    (f:Y→Z) (k:ℝ) (U:Frame Z A) (C:Scheme.Catalogue.Junctions.Certified H J f k U):
    Scheme.Catalogue.Junctions.Certified H G (f∘e) k U:=by
  refine ⟨C.1,C.2.1,C.2.2.1.comp e.injective,?_⟩
  intro x y;rw [graph_distance_relabel e conn];exact C.2.2.2 (e x) (e y)
def Proposal.relabelSource (p:Proposal Y) (e:X→Y):Proposal X:=
  ⟨p.X,p.F,p.send∘e,p.output⟩
theorem Proposal.relabelSource_valid (p:Proposal Y) (H:Diagram V E) (e:G≃g J) (conn:G.Connected)
    (q:ℚ) (ok:p.Valid H J q):(p.relabelSource e).Valid H G q:=
  ⟨ok.1,integer_certificate_relabel H e conn p.send q p.output ok.2⟩
#print axioms Proposal.relabelSource_valid
#print axioms graph_distance_relabel
#print axioms weighted_optimum_relabel
#print axioms integer_certificate_relabel
end KiwiLean.R412.Routing
