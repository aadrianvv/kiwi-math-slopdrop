import KiwiLean.R404.RingEndpointCharge
/-! # Charging an endpoint hit before an arbitrary, even adaptive, interior repaint

The walk after repainting need not have the original color. Stop it at
its first encounter with the repainted set. Until then every site is genuinely
open, and either the opposite endpoint or the last unchanged site is far away.
The same small event works for all assignments within the patch simultaneously. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set MeasureTheory KiwiLean.R398.Arm.Transform.Stop.Peel
theorem arm_before_repaint {V C W : Set Site} {ω : Config} {x y : Site} {ρ : Site → ℝ} {a b : ℝ}
    (path : Walk (W∩V) x y) (outside : x∉C) (unchanged : W∩Cᶜ⊆openSites ω)
    (start : ρ x≤a) (finish : b≤ρ y) (shoulder : ∀ u∈shore C, u∈V → b≤ρ u) :
    ω∈arm V ρ a b := by
  have f : (W∩V)∩Cᶜ ⊆ openSites ω∩V := fun _ hz => ⟨unchanged ⟨hz.1.1,hz.2⟩,hz.1.2⟩
  rcases path.stay_or_first_exit (D:=Cᶜ) outside with stay|⟨u,v,before,uv,_,inside⟩
  · exact ⟨x,y,start,finish,stay.mono f⟩
  have shoreU : u∈shore C := ⟨v,by simpa only [mem_compl_iff,not_not] using inside,uv⟩
  exact ⟨x,u,start,shoulder u shoreU before.target_mem.1.2,
    before.mono f⟩
theorem painted_trim_iff {I : Type*} {V C W P T P' T' : Set Site}
    (rho : I → Site → ℝ) {a b : ℝ} (p : P'⊆P) (t : T'⊆T)
    (lp : EndpointCharge V rho a b P P' T) (rt : EndpointCharge V rho a b T T' P)
    (off : Disjoint C (P∪T)) (shoulder : ∀ i u, u∈shore C → u∈V → b≤rho i u)
    {ω : Config} (unchanged : W∩Cᶜ⊆openSites ω) (good : ω∉⋃i,arm V (rho i) a b) :
    across (W∩V) P T ↔ across (W∩V) P' T' := by
  constructor
  · rintro ⟨x,hx,y,hy,path⟩
    have pay {x y : Site} (h : Walk (W∩V) x y) (ox : x∉C)
        (cost : ∃i,rho i x≤a ∧ b≤rho i y) : False := by
      obtain ⟨i,u,v⟩ := cost
      exact good (mem_iUnion.mpr ⟨i,arm_before_repaint h ox unchanged u v (shoulder i)⟩)
    have ox : x∉C := fun h => disjoint_left.mp off h (.inl hx)
    have oy : y∉C := fun h => disjoint_left.mp off h (.inr hy)
    exact ⟨x,of_not_not fun bad => pay path ox (lp x hx bad y hy path.target_mem.2),
      y,of_not_not fun bad => pay path.symm oy (rt y hy bad x hx path.symm.target_mem.2),path⟩
  rintro ⟨x,hx,y,hy,path⟩
  exact ⟨x,p hx,y,t hy,path⟩
#print axioms arm_before_repaint
#print axioms painted_trim_iff
end KiwiLean.R404.Triangular.RimRead
