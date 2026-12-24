import KiwiLean.R404.TriangularArmTranslation
import KiwiLean.R404.TriangularReservoirAtoms
import KiwiLean.R404.Dec23GPSLocalCyclicArms
/-! An actual pivotal site on the periodized triangular lattice produces
four physical rays at any lift of that site. No fundamental-square wall
appears. The carriers can be arbitrary abelian quotients of ℤ². -/
noncomputable section
namespace KiwiLean.R404.Triangular.PeriodicPlateau
open Set Function GPSLocal
open scoped Classical

variable {Γ:Type*} [AddCommGroup Γ]

def links (π:Site→+Γ) (U:Set Site) (A B:Set Γ):Prop:=∃a,π a∈A ∧ ∃b,π b∈B ∧ Walk U a b
def broadcast (π:Site→+Γ) (w:Γ→Bool):Config:=w ∘ π
def projectedConnection (π:Site→+Γ) (A B:Set Γ) (w:Γ→Bool):Prop:=links π (openSites (broadcast π w)) A B

/-- Only the prefix up to the *first* changed copy is used. -/
theorem first_contact {U F:Set Site}{a b:Site}(walk:Walk (U∪F) a b) (no:¬Walk U a b):
    ∃x∈F,Walk (insert x U) a x:=by
  by_cases aF:a∈F
  · exact ⟨a,aF,Walk.refl (mem_insert _ _)⟩
  rcases walk.stay_or_first_exit (D:=Fᶜ) aF with stay|⟨u,x,pre,edge,_,xf⟩
  · exact (no (stay.mono (fun _ hx=>hx.1.elim id (fun e=>(hx.2 e).elim)))).elim
  · have inF:x∈F:=by by_contra miss;exact xf miss
    have low:Walk U a u:=pre.mono (fun _ hx=>hx.1.elim id (fun e=>(hx.2 e).elim))
    exact ⟨x,inF,(low.mono (subset_insert _ _)).tail edge (mem_insert _ _)⟩

theorem recenter_prefix (π:Site→+Γ){U:Set Site}(period:∀z:Site,π z=0→∀u∈U,z+u∈U)
    {a b i:Site}(same:π b=π i) (w:Walk (insert b U) a b):
    ∃a':Site,π a'=π a ∧ Walk (insert i U) a' i:=by
  let z:=i-b
  have zero:π z=0:=by dsimp only [z];rw [map_sub,same,sub_self]
  have target:z+b=i:=sub_add_cancel _ _
  have W:=w.add_left z (V:=insert i U) (by
    intro u hu
    rcases hu with eq|inU
    · exact Or.inl (eq ▸ target)
    · exact Or.inr (period z zero u inU))
  exact ⟨z+a,by rw [map_add,zero,zero_add],target ▸ W⟩

/-- Cut the two ends of an arbitrary successful path at their first visits
to the failed fibre and translate both prefixes into one chosen lift. -/
theorem splice_one_lift (π:Site→+Γ){U:Set Site}(period:∀z:Site,π z=0→∀u∈U,z+u∈U)
    (A B:Set Γ) (i:Site) (yes:links π (U∪π ⁻¹' {π i}) A B) (no:¬links π U A B):
    links π (insert i U) A B:=by
  obtain ⟨a,ma,b,mb,path⟩:=yes
  have reject:¬Walk U a b:=fun w=>no ⟨a,ma,b,mb,w⟩
  obtain ⟨b₁,h₁,w₁⟩:=first_contact path reject
  obtain ⟨b₂,h₂,w₂⟩:=first_contact path.symm (fun w=>reject w.symm)
  obtain ⟨a',am,left⟩:=recenter_prefix π period (show π b₁=π i from h₁) w₁
  obtain ⟨b',bm,right⟩:=recenter_prefix π period (show π b₂=π i from h₂) w₂
  exact ⟨a',am ▸ ma,b',bm ▸ mb,left.trans right.symm⟩

theorem periodic_pivot_has_physical_rays (π:Site→+Γ) (A B:Set Γ) (w:Γ→Bool) (i:Site){t:ℕ}(t2:2≤t)
    (separated:Disjoint (boxAround i (t+1)) ((π ⁻¹' A)∪(π ⁻¹' B)))
    (yes:projectedConnection π A B (update w (π i) true))
    (no:¬projectedConnection π A B (update w (π i) false)):
    Nonempty (CyclicRays (broadcast π (update w (π i) false)) i t):=by
  let lo:=broadcast π (update w (π i) false)
  let U:=openSites lo
  have periodic:∀z:Site,π z=0→∀u∈U,z+u∈U:=by
    intro z hz u hu
    change Function.update w (π i) false (π (z+u))=true
    rw [map_add,hz,zero_add];exact hu
  have inc:openSites (broadcast π (update w (π i) true))⊆U∪π ⁻¹' {π i}:=by
    intro u hu;by_cases eq:π u=π i
    · exact Or.inr eq
    · left
      simpa only [U,lo,openSites,broadcast,mem_ofPred_eq,Function.comp_apply,Function.update_of_ne eq] using hu
  have enough:links π (U∪π ⁻¹' {π i}) A B:=by
    obtain ⟨a,ha,b,hb,path⟩:=yes
    exact ⟨a,ha,b,hb,path.mono inc⟩
  obtain ⟨a,ha,b,hb,path⟩:=splice_one_lift π periodic A B i enough no
  apply protected_cyclic_pivot (D:=univ) (A:=π ⁻¹' A) (B:=π ⁻¹' B) t2 (subset_univ _) separated
  · refine ⟨a,ha,b,hb,path.mono ?_⟩
    intro u hu
    refine ⟨?_,mem_univ _⟩
    by_cases eq:u=i
    · subst u;change update lo i true i=true;simp
    · have h:lo u=true:=hu.elim (fun e=>(eq e).elim) id
      simpa only [openSites,mem_ofPred_eq,Function.update_of_ne eq] using h
  · rintro ⟨u,ua,v,vb,c⟩
    apply no
    refine ⟨u,ua,v,vb,c.mono ?_⟩
    intro z hz
    by_cases eq:z=i
    · subst z
      have impossible:update lo i false i=true:=hz.1
      simp only [Function.update_self] at impossible
      contradiction
    · simpa only [openSites,mem_ofPred_eq,Function.update_of_ne eq] using hz.1

#print axioms splice_one_lift
#print axioms periodic_pivot_has_physical_rays
end KiwiLean.R404.Triangular.PeriodicPlateau