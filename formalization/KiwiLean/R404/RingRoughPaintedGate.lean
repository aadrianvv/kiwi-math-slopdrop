import KiwiLean.R404.RingRoughCapFork
import KiwiLean.R404.RingWiredExterior
import KiwiLean.R398.Dec23CriticalColorReversal
/-! # Exact near-contact versus genuine-bank gate on one unchanged coloring
Only the otherwise inaccessible outer macro layer is wired. If its opposite
colour does not already start at the genuine central bank, the flanking
crosscut forces a disjoint spare continuation of the current original arm. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404 KiwiLean.R404.Triangular KiwiLean.R404.Triangular.Pivotal KiwiLean.R404.Triangular.RimRead
open scoped Classical
theorem rough_painted_gate {V E F K T:Set Site} {L R C B P Q:Set Site}
    (hex:∀(U W:Set Site),V⊆U∪W→across U L R ∨ across W C B)
    (cross:∀(U W:Set Site),U⊆V→W⊆V→Disjoint U W→across U L R→¬across W P Q)
    (native:E⊆V) (near:E⊆K) (safe:Disjoint E (innerLedge V K)) (away:Disjoint F K)
    (capL:Disjoint L K) (capR:Disjoint R K) (start:C⊆T) (stop:Disjoint B T)
    (nearPath:∀x∈E,∃p∈P,Walk E p x) (farPath:∀x∈F,∃q∈Q,Walk (V\T) x q)
    (ω:Config) (op:ω∈roomPortCross V E F) (dark:flipColors ω∈roomPortCross V E F):
    flipColors ω∈roomPortCross V C (innerLedge V T) ∨
      ω∈disjointColorOccurrence (roomPortCross V E F) (roomPortCross V (contactPad E) (innerLedge V K)):=by
  let W:=(openSites ω∩V)∩T
  let Z:=(openSites (flipColors ω)∩V)∪(V\T)
  have covers:V⊆W∪Z:=by
    intro x xv
    by_cases h:x∈T
    · cases col:ω x
      · exact .inr (.inl ⟨by simp [openSites,flipColors,col],xv⟩)
      exact .inl ⟨⟨col,xv⟩,h⟩
    exact .inr (.inr ⟨xv,h⟩)
  rcases hex W Z covers with ⟨l,hl,r,hr,cap⟩|⟨c,hc,b,hb,path⟩
  · right
    obtain ⟨p,simple,cov⟩:=exists_simple_walk cap
    let A:={u|u∈p.support}
    have track:Walk A l r:=by
      have w:=walk_interval p (Nat.zero_le p.length) le_rfl
      rw [p.getVert_zero,p.getVert_length] at w
      exact w.mono (by rintro _ ⟨i,_,rfl⟩;exact p.getVert_mem_support i)
    refine rough_cap_spare simple (fun h=>disjoint_left.mp capL hl h) (fun h=>disjoint_left.mp capR hr h)
      (fun i hi=>(cov i hi).1) near safe away ?_ op
    by_contra! no
    let U:=(E∪(openSites (flipColors ω)∩V))∪(V\T)
    have subA:A⊆V:=fun i hi=>(cov i hi).1.2
    have subU:U⊆V:=union_subset (union_subset native inter_subset_right) sdiff_subset
    have off:Disjoint A U:=by
      apply disjoint_left.mpr
      rintro i ai ((ei|black)|outside)
      · exact no i ai ei
      · have together:=cov i ai
        have white:ω i=true:=together.1.1
        have eq:!(ω i)=true:=black.1
        simp [white] at eq
      exact outside.2 (cov i ai).2
    obtain ⟨x,xe,y,yf,arm⟩:=dark
    obtain ⟨s,sp,first⟩:=nearPath x xe
    obtain ⟨t,tq,last⟩:=farPath y yf
    apply cross A U subA subU off ⟨l,hl,r,hr,track⟩
    exact ⟨s,sp,t,tq,((first.mono (fun _ h=>Or.inl (Or.inl h))).trans
      (arm.mono (fun _ h=>Or.inl (Or.inr h)))).trans (last.mono subset_union_right)⟩
  left
  rcases path.stay_or_first_exit (start hc) with stay|⟨u,v,w,e,vin,vout⟩
  · exact (disjoint_left.mp stop hb (Walk.target_mem stay).2).elim
  have iv:v∈V:=vin.elim (fun h=>h.2) (fun h=>h.1)
  exact ⟨c,hc,u,⟨(Walk.target_mem w).2,v,iv,vout,e⟩,
    w.mono (fun z hz=>hz.1.resolve_right (fun out=>out.2 hz.2))⟩
#print axioms rough_painted_gate
end KiwiLean.R398.Arm.Transform.Stop.Peel
