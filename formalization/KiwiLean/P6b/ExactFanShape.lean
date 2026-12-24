import KiwiLean.P6b.ExactFanWord
import KiwiLean.P6b.ExactStarSupport
import KiwiLean.P6b.ExactNonstarWitness

/-! Legal pairwise-incident inversions all point across one
boundary. The physical supports characterizing this case are fans. -/
namespace KiwiLean.P6b.Exact
open Finset KiwiLean.P6b.ExactWordInversion
noncomputable section

variable {k n : ℕ} {m : Fin k → ℕ} {w : Interleaving m n} {σ : Within m}

def IsFan (S : Support m) : Prop :=
  ∃ (a b : Fin k) (p : Fin (m a)) (T : Finset (Fin (m b))),
    FanBoundary a b ∧ S = fan m a b p T

theorem IsFan.center {S : Support m} (h : IsFan S) : ∃ c, centered S c := by
  obtain ⟨a,b,p,T,_,rfl⟩ := h
  refine ⟨⟨a,p⟩,fun z hz ↦ ?_⟩
  obtain ⟨j,_,rfl⟩ := mem_fan.mp hz
  unfold link
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem IsFan.mono {S U : Support m} (h : IsFan S) (hu : U ⊆ S) : IsFan U := by
  obtain ⟨a,b,p,T,hab,rfl⟩ := h
  refine ⟨a,b,p,T.filter (fun j ↦ link m a b p j ∈ U),hab,?_⟩
  ext z
  rw [mem_fan]
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_fan.mp (hu hz)
    exact ⟨i,mem_filter.mpr ⟨hi,hz⟩,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact (mem_filter.mp hj).2

theorem no_disjoint_of_centered {α : Type} {S : Finset (α × α)} {c : α} (h : centered S c)
    {e f : α × α} (he : e ∈ S) (hf : f ∈ S) : ¬ EdgeDisjoint e f := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  rcases h e he with he|he <;> rcases h f hf with hf|hf <;> grind

theorem incident_of_fan (h : IsFan (wordSupport w σ)) : WordIncident w := by
  by_contra hn
  obtain ⟨a,b,c,d,hab,hcd,hdis⟩ := nonstar_edges w hn
  obtain ⟨x,hx⟩ := h.center
  have H := no_disjoint_of_centered hx (mem_wordSupport_at.mpr hab) (mem_wordSupport_at.mpr hcd)
  exact H ⟨(assign σ).injective.ne hdis.1,(assign σ).injective.ne hdis.2.1,
    (assign σ).injective.ne hdis.2.2.1,(assign σ).injective.ne hdis.2.2.2⟩

private theorem fan_of_links (S : Support m) (x : Blocks m) (b : Fin k) (hb : FanBoundary x.1 b)
    (h : ∀ u v, (u,v) ∈ S → u.1 < v.1 ∧ ((u = x ∧ v.1 = b) ∨ (v = x ∧ u.1 = b))) :
    IsFan S := by
  obtain ⟨a,p⟩ := x
  refine ⟨a,b,p,univ.filter (fun j ↦ link m a b p j ∈ S),hb,?_⟩
  ext ⟨u,v⟩
  rw [mem_fan]
  constructor
  · intro hz
    obtain ⟨hlt,⟨rfl,hv⟩|⟨rfl,hu⟩⟩ := h u v hz
    · obtain ⟨c,j⟩ := v
      change c = b at hv
      subst c
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rwa [link,ite_eq_left (show a < b from hlt)]
      · rw [link,ite_eq_left (show a < b from hlt)]
    · obtain ⟨c,j⟩ := u
      change c = b at hu
      subst c
      refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rwa [link,ite_eq_right (show b < a from hlt).not_gt]
      · rw [link,ite_eq_right (show b < a from hlt).not_gt]
  · rintro ⟨j,hj,he⟩
    exact he ▸ (mem_filter.mp hj).2

theorem fan_of_incident
    (adj : ∀ x y, Inv (wide (sorted w.property)) x y → y.1 = x.1+1)
    (hw : WordIncident w) (hn : (wordSupport w σ).Nonempty) : IsFan (wordSupport w σ) := by
  let f := (zeroSlots m).symm.trans (assign σ)
  let W := wide (sorted w.property)
  have he (x y) : (f x,f y) ∈ wordSupport w σ ↔ Inv W x y := by
    exact mem_wordSupport_at (x := (zeroSlots m).symm x) (y := (zeroSlots m).symm y)
  obtain ⟨⟨u,v⟩,huv⟩ := hn
  obtain ⟨x,rfl⟩ := f.surjective u
  obtain ⟨y,rfl⟩ := f.surjective v
  have hxy := (he x y).mp huv
  obtain ⟨c,l,hc,hl,hor⟩ := single_boundary_star W adj hw (.inl hxy)
  have hbound : l < k := by
    rcases hc x y (.inl hxy) with h|h
    · subst x
      exact (hl y (.inl hxy)).symm.trans_lt (slot_bound y)
    · subst y
      exact (hl x (.inr hxy)).symm.trans_lt (slot_bound x)
  let b : Fin k := ⟨l,hbound⟩
  refine fan_of_links _ (f c) b (hor.imp Eq.symm Eq.symm) ?_
  intro u v huv
  obtain ⟨z,rfl⟩ := f.surjective u
  obtain ⟨t,rfl⟩ := f.surjective v
  have hz := (he z t).mp huv
  refine ⟨Fin.lt_def.mpr hz.1,?_⟩
  rcases hc z t (.inl hz) with h|h
  · subst z
    exact Or.inl ⟨rfl,Fin.ext (hl t (.inl hz))⟩
  · subst t
    exact Or.inr ⟨rfl,Fin.ext (hl z (.inr hz))⟩

#print axioms fan_of_incident
#print axioms incident_of_fan
end
end KiwiLean.P6b.Exact
