import KiwiLean.R404.Dec26SignedFromOneTip
/-! Full finite-board signed endpoint for the actual two wired
terminals. Both the single physical collar formulation and the
unbounded-exterior formulation are equivalent to nonconnection in the
original field; the latter can therefore be used for gluing, the former
for native compact chart coverage. No source patches or new axioms. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

def onboardWhite (D P Q:Rect)(k:ℕ)(ω:Config):Set Site:=
  D.sites∩(openSites ω \ (core D P k ∪ core D Q k))

private theorem finite_rectangle (D:Rect):D.sites.Finite:=by
  have eq:D.sites=Icc D.xlo D.xhi ×ˢ Icc D.ylo D.yhi:=by
    ext xy
    change (_∧_∧_∧_) ↔ ((_∧_)∧(_∧_))
    tauto
  rw [eq]
  exact (finite_Icc _ _).prod (finite_Icc _ _)

theorem signed_four_experiments (D P Q:Rect)(k:ℕ){x y:Site}
    (hx:x∈core D P k)(hy:y∈core D Q k)(ω:Config):
    (¬wireRead D P Q k false ω) ↔
      WindingEvent (((D.grow 1).sites \ D.sites) ∪ onboardWhite D P Q k ω) x y:=by
  let A:=core D P k
  let B:=core D Q k
  let U:=(((D.sites∩{z|ω z=false})\(A∪B))∪B)∪A
  have asub:A⊆U:=subset_union_right
  have bsub:B⊆U:=subset_union_right.trans subset_union_left
  have xy:wireRead D P Q k false ω↔Walk U x y:=by
    constructor
    · rintro ⟨u,hu,v,hv,path⟩
      exact ((core_walk D P k hx hu).mono asub).trans (path.trans ((core_walk D Q k hv hy).mono bsub))
    exact fun w=>⟨x,hx,y,hy,w⟩
  have ud:U⊆D.sites:=by
    rintro u ((q|b)|a)
    · exact q.1.1
    · exact b.2
    exact a.2
  have adj:∀u∈U,∀v,adjacent u v→v∈(D.grow 1).sites:=by
    rintro ⟨a,b⟩ u ⟨s,t⟩ ed
    obtain ⟨_,_,_,_⟩:=ud u
    have e:=(Frame.enum_adjacent a b s t).mp ed
    change _≤s ∧ s≤_ ∧ _≤t ∧ t≤_
    dsimp only [Rect.grow]
    omega
  have rep:(D.grow 1).sites\U=((D.grow 1).sites\D.sites)∪onboardWhite D P Q k ω:=by
    ext z
    constructor
    · rintro ⟨rim,non⟩
      by_cases inside:z∈D.sites
      · have na:z∉A∪B:=fun h=>non (h.elim (fun a=>asub a) (fun b=>bsub b))
        have val:ω z=true:=by
          by_contra no
          have neg:ω z=false:=by cases eq:ω z <;>simp_all
          exact non (Or.inl (Or.inl ⟨⟨inside,neg⟩,na⟩))
        exact Or.inr ⟨inside,val,na⟩
      exact Or.inl ⟨rim,inside⟩
    rintro (out|raw)
    · exact ⟨out.1,fun v=>out.2 (ud v)⟩
    refine ⟨D.self_grow 1 raw.1,?_⟩
    rintro ((z₀|b)|a)
    · exact Bool.false_ne_true (z₀.1.2.symm.trans raw.2.1)
    · exact raw.2.2 (Or.inr b)
    exact raw.2.2 (Or.inl a)
  rw [xy,finite_signed_from_one_tip U (D.grow 1).sites ((finite_rectangle D).subset ud) adj (asub hx) (bsub hy),rep]

theorem whole_exterior_exact (D P Q:Rect)(k:ℕ){x y:Site}(hx:x∈core D P k)(hy:y∈core D Q k)(ω:Config):
    (¬wireRead D P Q k false ω)↔ WindingEvent (fullWhite D P Q k ω) x y:=by
  refine ⟨?_,whole_exterior_blocks_wire D P Q k hx hy ω⟩
  intro no
  obtain ⟨a,p,stored,nonzero⟩:=(signed_four_experiments D P Q k hx hy ω).mp no
  exact ⟨a,p,fun z hz=>(stored z hz).elim (fun c=>Or.inl c.2) (fun o=>Or.inr o.2),nonzero⟩

#print axioms signed_four_experiments
#print axioms whole_exterior_exact
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

