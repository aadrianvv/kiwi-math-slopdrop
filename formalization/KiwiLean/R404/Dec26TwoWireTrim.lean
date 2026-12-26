import KiwiLean.R404.Dec26ExteriorTail
import KiwiLean.R404.RingWiredExterior

/-! Crop both artificially wired exterior sets entirely off a path. No
connectivity of either exterior set is assumed, only that the two sets
are disjoint and no single lattice edge joins them. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual
open Set RimRead ArcRead
open scoped Classical
noncomputable section

theorem two_wire_trim {U L R:Set Site} (off:Disjoint L R)
    (apart:∀a∈L,∀b∈R,¬adjacent a b):
    across ((U∪R)∪L) L R ↔ across U (shore L) (shore R) := by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    have ext:y∈wire (U∪R) L:=⟨x,hx,path⟩
    rcases wire_last.mp ext with bad|⟨a,al,b,ab,rem⟩
    · exact (disjoint_left.mp off bad hy).elim
    have after:b∈wire U R:=⟨y,hy,rem.symm⟩
    rcases wire_last.mp after with bad|⟨r,rr,v,rv,vu⟩
    · exact (apart a al b bad ab).elim
    exact ⟨b,⟨a,al,adjacent_symm ab⟩,v,⟨r,rr,adjacent_symm rv⟩,vu.symm⟩
  rintro ⟨b,⟨a,al,ba⟩,v,⟨r,rr,vr⟩,p⟩
  let V:=(U∪R)∪L
  have f:Walk V a b:=(Walk.refl (show a∈V from Or.inr al)).tail
    (adjacent_symm ba) (Or.inl (Or.inl p.1))
  have g:Walk V b v:=p.mono fun _ hz=>Or.inl (Or.inl hz)
  exact ⟨a,al,r,rr,(f.trans g).tail vr (Or.inl (Or.inr rr))⟩

theorem across_replace_inside {D U P Q A B:Set Site}(u:U⊆D)
    (a:∀x∈D,x∈P ↔ x∈A)(b:∀x∈D,x∈Q ↔ x∈B):
    across U P Q ↔ across U A B := by
  constructor
  · rintro ⟨x,p,y,q,w⟩
    exact ⟨x,(a x (u w.1)).mp p,y,(b y (u w.target_mem)).mp q,w⟩
  rintro ⟨x,p,y,q,w⟩
  exact ⟨x,(a x (u w.1)).mpr p,y,(b y (u w.target_mem)).mpr q,w⟩

theorem across_faces {W L R F H:Set Site}
    (insideL:∀x∈F,x∈W→x∈L)(insideR:∀x∈H,x∈W→x∈R)
    (joinL:∀x∈L,∃a∈F,Walk W a x)(joinR:∀x∈R,∃b∈H,Walk W x b):
    across W F H ↔ across W L R := by
  constructor
  · rintro ⟨x,f,y,h,p⟩
    exact ⟨_,insideL _ f p.1,_,insideR _ h p.target_mem,p⟩
  rintro ⟨x,l,y,r,p⟩
  obtain ⟨a,af,ax⟩:=joinL x l
  obtain ⟨b,bh,yb⟩:=joinR y r
  exact ⟨a,af,b,bh,(ax.trans p).trans yb⟩

#print axioms two_wire_trim
#print axioms across_faces
end
end KiwiLean.R404.Triangular.Drive.BankDual
