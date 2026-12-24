import KiwiLean.R404.SwitchInterface
import KiwiLean.R404.Dec23GPSArmSeparation

/-! Four consecutive spokes and the winding obstruction between the
opposite ones. Attach the two unused rays to the last spoke for the
geometric obstruction only. No colour condition is imposed there. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Switch
open Set Clock Function GPSLocal PlaneCell
open scoped Classical

def dir (i : Fin 4) : Fin 6 := Fin.castLE (by decide : 4 ≤ 6) i
def spoke (i : Fin 4) : Site := neighbor (dir i)

theorem dir_order : StrictMono dir := fun _ _ h => h

def Balanced (f : Fin 4 → Bool) : Prop :=
  ∀ c, ∃ i j, i ≠ j ∧ f i = c ∧ f j = c

structure Star (R : ℕ) (ω : Config) where
  col : Fin 4 → Bool
  both : Balanced col
  region : Fin 4 → Set Site
  disjoint : Pairwise (Disjoint on region)
  inside : ∀ i, region i ⊆ shell R
  pure : ∀ i, ∀ x ∈ region i, ω x = col i
  start : ∀ i, ∀ x ∈ region i, adjacent 0 x → x = spoke i
  conn : ∀ i, ∀ x ∈ region i, Walk (region i) (spoke i) x
  ends : ∀ i, ∃ x ∈ region i, latticeDist 0 x = R

variable {R : ℕ} {ω : Config}

def side (i : Fin 4) : Bool := parityColor true i

namespace Star
variable (A : Star R ω)

theorem path (i : Fin 4) : ∃ t, latticeDist 0 t = R ∧ Walk (A.region i) (spoke i) t := by
  obtain ⟨x,hx,edge⟩ := A.ends i
  exact ⟨x,edge,A.conn i x hx⟩

theorem base (i : Fin 4) : spoke i ∈ A.region i := by
  obtain ⟨_,_,p⟩ := A.path i
  exact p.1

theorem no_link {i j : Fin 4} (ne : i ≠ j) (eq : side i = side j)
    {U : Set Site} (room : U ⊆ shell R)
    (apart : ∀ k, side k ≠ side i → Disjoint U (A.region k)) :
    ¬Walk U (spoke i) (spoke j) := by
  intro walk
  let V := insert (0:Site) U
  have inside : V ⊆ boxAround 0 R := by
    rintro u (hub|h)
    · rw [hub];simp [boxAround,latticeDist_self]
    exact (room h).1
  have coord (l : Fin 4) : spoke l = starRay 0 (bundleDir dir l) := by
    have H := clock_to_star 0 (bundleDir dir l)
    rw [zero_add,show bundleDir dir l+1=dir l by unfold bundleDir;omega] at H
    exact H
  have trip (k : Fin 4) (other : side k ≠ side i) :
      exteriorCell V 0 R (star 0 (bundleDir dir k)) := by
    obtain ⟨y,far,path⟩ := A.path k
    apply exit_ray_exterior inside far
    rw [←coord]
    refine path.mono ?_
    intro u hu
    rintro (e|mem)
    · exact (A.inside _ hu).2 e
    exact disjoint_left.mp (apart _ other) mem hu
  have home : (0:Site)∈V := mem_insert _ _
  have P : Walk (V \ {0}) (starRay 0 (bundleDir dir i)) (starRay 0 (bundleDir dir j)) := by
    rw [←coord,←coord]
    exact walk.mono (V:=V \ {0}) fun _ h => ⟨Or.inr h,(room h).2⟩
  obtain ⟨s,t,cs,ct,order,cases⟩ := found dir dir_order (col:=true) ne eq
  rcases cases with H|H
  · exact exterior_no_path home order (trip _ cs) (trip _ ct) H.1 H.2 P
  exact exterior_no_path home order (trip _ cs) (trip _ ct) H.1 H.2 P.symm

def extended (i : Fin 4) : Set Site :=
  A.region i ∪ {x | i = 3 ∧ (x = neighbor 4 ∨ x = neighbor 5)}

theorem expanded {i : Fin 4} : A.region i ⊆ A.extended i := subset_union_left

theorem extended_disjoint {i j : Fin 4} (ne : i ≠ j) : Disjoint (A.extended i) (A.region j) := by
  apply disjoint_left.mpr
  rintro x (h|⟨_,extra⟩) g
  · exact disjoint_left.mp (A.disjoint ne) h g
  rcases extra with rfl|rfl
  · have eq := neighbor_injective (A.start _ _ g (neighbor_adjacent 4))
    unfold dir at eq
    fin_cases j <;> contradiction
  have eq := neighbor_injective (A.start _ _ g (neighbor_adjacent 5))
  unfold dir at eq
  fin_cases j <;> contradiction

theorem extended_room (rp : 1 ≤ R) (i : Fin 4) : A.extended i ⊆ shell R := by
  rintro x (h|⟨_,extra⟩)
  · exact A.inside _ h
  rcases extra with rfl|rfl
  · exact ⟨(show latticeDist 0 (neighbor 4) = 1 from rfl).le.trans rp,by decide⟩
  exact ⟨(show latticeDist 0 (neighbor 5) = 1 from rfl).le.trans rp,by decide⟩

theorem extended_conn (i : Fin 4) (x : Site) (hx : x ∈ A.extended i) :
    Walk (A.extended i) (spoke i) x := by
  rcases hx with h|⟨rfl,extra⟩
  · exact (A.conn i _ h).mono A.expanded
  have first : Walk (A.extended 3) (spoke 3) (neighbor 4) :=
    (Walk.refl (A.expanded (A.base 3))).tail
      (by norm_num [spoke,dir,neighbor,adjacent]) (Or.inr ⟨rfl,Or.inl rfl⟩)
  rcases extra with rfl|rfl
  · exact first
  exact first.tail (by norm_num [neighbor,adjacent]) (Or.inr ⟨rfl,Or.inr rfl⟩)

end Star
#print axioms Star.no_link
end KiwiLean.R404.Triangular.Switch
