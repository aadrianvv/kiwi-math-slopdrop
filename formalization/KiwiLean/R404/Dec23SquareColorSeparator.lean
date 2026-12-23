import KiwiLean.R404.Dec23GPSContinuumStrip
import Mathlib.Topology.UrysohnsLemma
/-! In a compact Hausdorff space, failure of a closed color to cross between
two disjoint closed sides is witnessed by a continuous coordinate which
takes values 0 or 1 on every point of that color and prescribes the exact
side values everywhere, even on points of the other color. -/
noncomputable section
namespace KiwiLean.R404.SquareDuality
open Set TopologicalSpace

def touches {X:Type*} [TopologicalSpace X](A L R:Set X):Prop:=
  ∃K:Set X,IsCompact K ∧ IsPreconnected K ∧ K⊆A ∧ (K∩L).Nonempty ∧ (K∩R).Nonempty

theorem closed_color_separator {X:Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {A L R:Set X}(ca:IsClosed A)(cl:IsClosed L)(cr:IsClosed R)(lr:Disjoint L R)
    (miss:¬touches A L R):
    ∃f:C(X,ℝ),(∀x∈L,f x=0) ∧ (∀x∈R,f x=1) ∧ ∀x∈A,f x=0 ∨ f x=1:=by
  let : CompactSpace A:=isCompact_iff_compactSpace.mp ca.isCompact
  let a:Set A:=Subtype.val ⁻¹' L
  let b:Set A:=Subtype.val ⁻¹' R
  have no:∀x∈a,∀y∈b,y∉connectedComponent x:=by
    intro x xl y yr yc
    apply miss
    let K:=connectedComponent x
    refine ⟨Subtype.val '' K,isClosed_connectedComponent.isCompact.image continuous_subtype_val,
      isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn,?_,?_,?_⟩
    · exact fun _ ⟨z,_,e⟩=>e ▸ z.prop
    · exact ⟨x.val,mem_image_of_mem _ mem_connectedComponent,xl⟩
    · exact ⟨y.val,mem_image_of_mem _ yc,yr⟩
  obtain ⟨U,uc,inU,off⟩:=GPSContinuum.clopen_separation (cl.preimage continuous_subtype_val)
    (cr.preimage continuous_subtype_val) no
  let V:Set X:=L ∪ (Subtype.val '' U)
  let W:Set X:=R ∪ (Subtype.val '' Uᶜ)
  have vc:IsClosed V:=cl.union (uc.isClosed.isCompact.image continuous_subtype_val).isClosed
  have wc:IsClosed W:=cr.union (uc.isOpen.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have vw:Disjoint V W:=by
    apply disjoint_left.mpr
    rintro z (zl|⟨u,uu,rfl⟩) (zr|⟨v,vn,eq⟩)
    · exact disjoint_left.mp lr zl zr
    · apply vn;apply inU;change (v:X)∈L;rw [eq];exact zl
    · exact disjoint_left.mp off uu zr
    · exact vn (Subtype.ext eq ▸ uu)
  obtain ⟨f,zero,one,_⟩:=exists_continuous_zero_one_of_isClosed vc wc vw
  refine ⟨f,fun x xl=>zero (Or.inl xl),fun x xr=>one (Or.inl xr),?_⟩
  intro x xa
  let u:A:=⟨x,xa⟩
  by_cases uq:u∈U
  · exact Or.inl (zero (Or.inr (mem_image_of_mem _ uq)))
  · exact Or.inr (one (Or.inr (mem_image_of_mem _ (show u∈Uᶜ from uq))))

#print axioms closed_color_separator
end KiwiLean.R404.SquareDuality