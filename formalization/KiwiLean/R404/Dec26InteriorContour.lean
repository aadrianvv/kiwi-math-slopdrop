import KiwiLean.R404.Dec26BoundedSimpleSeparator
import KiwiLean.R404.Dec26SolidHoles
/-! An absence between two actual, thickened blue ports is a *positive
white* event in a fixed finite window: one literal simple white circuit,
with only the first exterior lattice collar deterministically white.
All vertices on the two wired cores themselves are forbidden. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

private theorem sites_prod (P:Rect):
    P.sites=Icc P.xlo P.xhi ×ˢ Icc P.ylo P.yhi:=by
  ext ⟨x,y⟩
  change (_∧_∧_∧_) ↔ ((_∧_) ∧ (_∧_))
  tauto

private theorem sites_finite (P:Rect):P.sites.Finite:=by
  rw [sites_prod]
  exact (finite_Icc _ _).prod (finite_Icc _ _)

theorem core_walk (D P:Rect)(k:ℕ){x y:Site}
    (hx:x∈core D P k)(hy:y∈core D P k):Walk (core D P k) x y:=by
  let G:=P.grow k
  let X:=Icc (max G.xlo D.xlo) (min G.xhi D.xhi)
  let Y:=Icc (max G.ylo D.ylo) (min G.yhi D.yhi)
  have eq:core D P k=X×ˢY:=by
    ext ⟨a,b⟩
    change ((_≤a ∧ a≤_ ∧ _≤b ∧ b≤_) ∧ (_≤a ∧ a≤_ ∧ _≤b ∧ b≤_)) ↔
      ((max G.xlo D.xlo≤a ∧ a≤min G.xhi D.xhi) ∧ (max G.ylo D.ylo≤b ∧ b≤min G.yhi D.yhi))
    dsimp only [G];simp only [max_le_iff,le_min_iff];tauto
  rw [eq] at hx hy ⊢
  exact (walk_integer_row hx.2 hx.1 hy.1).trans (walk_integer_column hy.1 hx.2 hy.2)

def whiteContour (D P Q:Rect)(k:ℕ)(x y:Site)(ω:Config):Prop:=
  ∃C:LatticeCycle,y∉C.inside x ∧ C.vertices⊆(D.grow 1).sites ∧
    Disjoint C.vertices (core D P k∪core D Q k) ∧
    ∀z∈C.vertices,z∈D.sites→ω z=true

theorem absent_wire_iff_white_contour (D P Q:Rect)(k:ℕ){x y:Site}
    (hx:x∈core D P k)(hy:y∈core D Q k)(ω:Config):
    (¬wireRead D P Q k false ω)↔whiteContour D P Q k x y ω:=by
  let A:=core D P k
  let B:=core D Q k
  let E:=D.sites∩{z|ω z=false}
  let U:=((E\(A∪B))∪B)∪A
  have asub:A⊆U:=subset_union_right
  have bsub:B⊆U:=subset_union_right.trans subset_union_left
  have xy:wireRead D P Q k false ω ↔ Walk U x y:=by
    constructor
    · rintro ⟨a,ha,b,hb,w⟩
      exact ((core_walk D P k hx ha).mono asub).trans (w.trans ((core_walk D Q k hb hy).mono bsub))
    exact fun w=>⟨x,hx,y,hy,w⟩
  have subD:U⊆D.sites:=by
    intro z h
    rcases h with (h|h)|h
    · exact h.1.1
    · exact h.2
    exact h.2
  have collar:∀a∈U,∀b,adjacent a b→b∈(D.grow 1).sites:=by
    rintro ⟨a,b⟩ m ⟨u,v⟩ e
    obtain ⟨ax,xb,by',yh⟩:=subD m
    have H:=(Frame.enum_adjacent a b u v).mp e
    change _∧_∧_∧_
    dsimp only [Rect.grow]
    omega
  rw [xy,bounded_simple_separator (sites_finite (D.grow 1)) (subD.trans (D.self_grow 1))
    collar (asub hx) (bsub hy)]
  constructor
  · rintro ⟨C,sep,col⟩
    refine ⟨C,sep,fun _ hz=>(col hz).1,disjoint_left.mpr ?_,?_⟩
    · intro z hz h
      exact (col hz).2 (h.elim (fun h=>asub h) (fun h=>bsub h))
    intro z hz zd
    have outside:= (col hz).2
    have nh:z∉A∪B:=fun h=>outside (h.elim (fun h=>asub h) (fun h=>bsub h))
    by_contra v
    have cb:ω z=false:=by cases eq:ω z <;>simp_all
    exact outside (Or.inl (Or.inl ⟨⟨zd,cb⟩,nh⟩))
  rintro ⟨C,sep,inside,off,white⟩
  refine ⟨C,sep,fun z cz=>⟨inside cz,?_⟩⟩
  rintro ((⟨⟨zd,col⟩,_⟩|b)|a)
  · exact Bool.false_ne_true (col.symm.trans (white z cz zd))
  · exact disjoint_left.mp off cz (Or.inr b)
  exact disjoint_left.mp off cz (Or.inl a)

theorem whiteContour_monotone (D P Q:Rect)(k:ℕ)(x y:Site){u v:Config}
    (more:∀z∈D.sites,u z=true→v z=true):
    whiteContour D P Q k x y u→whiteContour D P Q k x y v:=by
  rintro ⟨C,sep,bounded,cores,white⟩
  exact ⟨C,sep,bounded,cores,fun z hz hD=>more z hD (white z hz hD)⟩

#print axioms absent_wire_iff_white_contour
#print axioms whiteContour_monotone
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

