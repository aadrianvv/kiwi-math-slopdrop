import KiwiLean.R398.CardyGridSlide

/-!
# Extending a closed form through the exterior

Every defect on a prescribed finite grid can be moved beyond the grid,
one at a time, without changing any edge internal to the actual domain.
The hypothesis used to route a defect is exactly the no-holes clause
of the lattice domain definition.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid

open KiwiLean.R404.Triangular MeasureTheory Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def complete (V : Set Site) (x : Site) : Prop :=
  x ∈ V ∧ x+east ∈ V ∧ x+north ∈ V ∧ x+east+north ∈ V

def agrees (V : Set Site) (h v a b : Site → ℂ) : Prop :=
  (∀ x ∈ V, x+east ∈ V → a x = h x) ∧ (∀ x ∈ V, x+north ∈ V → b x = v x)

variable {V : Set Site} {p : Site} {h v a b : Site → ℂ}

theorem agrees.curl_eq (e : agrees V h v a b) (full : complete V p) :
    curl a b p = curl h v p := by
  obtain ⟨x,y,z,t⟩ := full
  have t' : p+north+east ∈ V := by rwa [add_right_comm]
  rw [curl,curl,e.1 _ x y,e.2 _ y t,e.2 _ x z,e.1 _ z t']

theorem slide_out (off : ¬ complete V p) : ∃ q ∉ V, Slide V p q := by
  by_cases x : p ∈ V
  · by_cases y : p+east ∈ V
    · by_cases z : p+north ∈ V
      · have t : p+east+north ∉ V := fun h => off ⟨x,y,z,h⟩
        exact ⟨_,t,(Slide.right (Or.inr t)).trans (Slide.up (Or.inl t))⟩
      exact ⟨_,z,Slide.up (Or.inl z)⟩
    exact ⟨_,y,Slide.right (Or.inl y)⟩
  exact ⟨_,x,Slide.refl _ _⟩

theorem slide_far (dom : Domain V) (off : ¬ complete V p) {S : Set Site} (fin : S.Finite) :
    ∃ q ∉ S, Slide V p q := by
  obtain ⟨x,hx,s⟩ := slide_out off
  obtain ⟨R,cap⟩ := (fin.image euclideanRadius).bddAbove
  obtain ⟨q,path,gt⟩ := dom.2.2.2 x hx R
  exact ⟨q,fun mem => gt.not_ge (cap (mem_image_of_mem _ mem)),s.trans (Slide.walk path)⟩

theorem repair (dom : Domain V) (closed : ∀ x, complete V x → curl h v x = 0)
    {S : Set Site} (fin : S.Finite) :
    ∃ a b, agrees V h v a b ∧ ∀ x ∈ S, curl a b x = 0 := by
  classical
  induction S, fin using Set.Finite.induction_on with
  | empty => exact ⟨h,v,⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,by simp⟩
  | @insert p S new old ih =>
    obtain ⟨a,b,e,f⟩ := ih
    by_cases ok : curl a b p = 0
    · exact ⟨a,b,e,by simpa only [Set.forall_mem_insert] using And.intro ok f⟩
    have off : ¬ complete V p := fun hp => ok ((e.curl_eq hp).trans (closed p hp))
    obtain ⟨q,out,move⟩ := slide_far dom off (old.insert p)
    obtain ⟨i,j,free,defect⟩ := move (curl a b p)
    refine ⟨a-i,b-j,⟨fun x hx hy => by rw [Pi.sub_apply,free.1 x hx hy,sub_zero,e.1 x hx hy],
      fun x hx hy => by rw [Pi.sub_apply,free.2 x hx hy,sub_zero,e.2 x hx hy]⟩,?_⟩
    intro x hx
    have neq : x ≠ q := by rintro rfl;exact out hx
    have expr : curl (a-i) (b-j) x = curl a b x - curl i j x := by
      simp only [curl,Pi.sub_apply];ring
    rw [expr,defect]
    rcases Set.mem_insert_iff.mp hx with rfl|hs
    · simp [dotAt,neq]
    · have diff : x ≠ p := by rintro rfl;exact new hs
      simp [dotAt,diff,neq,f x hs]

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.SC.Grid
