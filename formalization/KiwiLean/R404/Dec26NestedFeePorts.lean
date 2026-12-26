import KiwiLean.R404.Dec26NestedMeshSpacing
import KiwiLean.R404.Dec26PhysicalTranslatedFee
/-! Genuine physical two-port data for the common inner chart and any
bounded perturbation of arbitrary endpoints on the larger board. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead LatticeWalkGraph MeasureTheory Filter GPSPlane.Cutoff.Moment.Seam
open scoped Classical Topology
noncomputable section

structure FeePorts (D P Q:Rect)(m w:ℕ):Prop where
  pin:P.inside D
  qin:Q.inside D
  nonP:P.sites.Nonempty
  nonQ:Q.sites.Nonempty
  spanP:integerSpan P w
  spanQ:integerSpan Q w
  apart:∀x∈P.sites,∀y∈Q.sites,m≤latticeDist x y

theorem FeePorts.cost {D P Q:Rect}{m w e:ℕ}{μ:Measure Config}{δ:ℝ}
    (T:FeePorts D P Q m w)(fee:boundedPortFee μ w m e δ):
    μ.real (SingleMove.charge D P Q e)<δ:=
  fee D P Q T.pin T.qin T.nonP T.nonQ T.spanP T.spanQ T.apart

theorem room_inside_trans {A B C:Rect}(ab:A.inside B)(bc:B.inside C):A.inside C:=by
  dsimp only [Rect.inside] at ab bc ⊢
  omega

theorem FeePorts.larger {D P Q E:Rect}{m w:ℕ}(T:FeePorts D P Q m w)(inE:D.inside E):
    FeePorts E P Q m w:={T with pin:=room_inside_trans T.pin inE, qin:=room_inside_trans T.qin inE}

theorem rect_grow_mono (D:Rect){e E:ℕ}(leq:e≤E):(D.grow e).inside (D.grow E):=by
  dsimp only [Rect.grow,Rect.inside]
  omega

theorem near_edges_mono {P Q:Rect}{e E:ℕ}(h:nearEdges P Q e)(leq:e≤E):nearEdges P Q E:=
  ⟨room_inside_trans h.1 (rect_grow_mono _ leq),room_inside_trans h.2 (rect_grow_mono _ leq)⟩

theorem valid_has_site {P:Rect}(v:validRect P):P.sites.Nonempty:=
  ⟨(P.xlo,P.ylo),le_rfl,v.1,le_rfl,v.2⟩

theorem nested_source_ports {D P Q:Rect}{B m:ℕ}(u:Site)(span:coordBound D B)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(dis:Disjoint P.sites Q.sites):
    FeePorts (movedBoard (Frame.scaleRect D m) u) (movedBoard (Frame.scaleRect P m) u)
      (movedBoard (Frame.scaleRect Q m) u) m (m*(4*B+2)):=by
  have here (A:Rect)(a:A.inside D):
      (movedBoard (Frame.scaleRect A m) u).inside (movedBoard (Frame.scaleRect D m) u):=by
    obtain ⟨l,r,b,t⟩:=a
    dsimp only [movedBoard,Frame.scaleRect,Rect.inside]
    exact ⟨add_le_add (mul_le_mul_of_nonneg_right l (Int.natCast_nonneg m)) le_rfl,
      add_le_add (mul_le_mul_of_nonneg_right r (Int.natCast_nonneg m)) le_rfl,
      add_le_add (mul_le_mul_of_nonneg_right b (Int.natCast_nonneg m)) le_rfl,
      add_le_add (mul_le_mul_of_nonneg_right t (Int.natCast_nonneg m)) le_rfl⟩
  have point (A:Rect)(v:validRect A):(movedBoard (Frame.scaleRect A m) u).sites.Nonempty:=by
    obtain ⟨z,hz⟩:=valid_has_site v
    exact ⟨u+magnify m z,(moved_site _ _ _).mpr (magnify_inside_rect _ hz)⟩
  have width (A:Rect)(a:A.inside D):integerSpan (movedBoard (Frame.scaleRect A m) u) (m*(4*B+2)):=by
    apply (shifted_integer_span ..).mpr
    exact growing_bracket_span (m:=m) (a:=0) (e:=0) span a (near_edges_refl _ _) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨here _ pin,here _ qin,point _ vp,point _ vq,width _ pin,width _ qin,?_⟩
  intro x hx y hy
  have old {A:Rect}{z:Site}(h:z∈(movedBoard A u).sites):-u+z∈A.sites:=
    (moved_site A u (-u+z)).mp (by simpa only [add_neg_cancel_left] using h)
  have earlier:=integral_terminal_gap vp vq dis (old hx) (old hy)
  rwa [latticeDist_add_left] at earlier

theorem nested_target_ports {D P Q E P' Q':Rect}{B m a e:ℕ}(span:coordBound D B)
    (vp:validRect P)(vq:validRect Q)(pin:P.inside D)(qin:Q.inside D)(dis:Disjoint P.sites Q.sites)
    (pe:P'.inside E)(qe:Q'.inside E)(p':validRect P')(q':validRect Q')
    (pn:nearEdges P' (Frame.scaleRect P (m+a)) e)(qn:nearEdges Q' (Frame.scaleRect Q (m+a)) e)
    (len:2*e≤a)(big:a≤m):
    FeePorts E P' Q' m (m*(4*B+2)):=by
  refine ⟨pe,qe,valid_has_site p',valid_has_site q',
    growing_bracket_span span pin pn big (by omega),growing_bracket_span span qin qn big (by omega),?_⟩
  intro x hx y hy
  have far:=near_edges_gap vp vq dis pn qn hx hy
  omega

#print axioms nested_source_ports
#print axioms nested_target_ports
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

