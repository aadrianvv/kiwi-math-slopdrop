import KiwiLean.R404.SquareCut
import KiwiLean.R404.TriangularMacroCompactTests

/-! Disjoint connections to all possible exits on separated patches.
The contacts can be selected after the inner connections have been fixed. -/

namespace KiwiLean.R404.Triangular.Switch
open Set Wire Square

namespace Square.Face
variable {R h : ℕ} (a : Face R h)

def rim : Set Site :=
  {z | ∃ v : ℤ, a.y-h ≤ v ∧ v ≤ a.y+h ∧ z = a.atPt (R-1) v}

theorem rim_bounds (pos : 1 ≤ h) {z : Site} (hz : z ∈ a.rim) :
    z ∈ boxAround a.center (h+1) ∧ latticeDist 0 z = R-1 ∧ 2 ≤ hexRad z := by
  obtain ⟨v,l,u,rfl⟩ := hz
  have := a.margin
  change latticeDist a.center _ ≤ h+1 ∧ _
  rw [center,dist,rad,hex]
  omega

theorem rim_neighbor (pos : 1 ≤ h) {z : Site}
    (near : z ∈ boxAround a.center h) (radius : latticeDist 0 z = R) :
    ∃ t ∈ a.rim, Walk (insert a.pin a.rim) a.pin t ∧ adjacent t z := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (orientSite_involutive a.swap a.turn).surjective z
  change latticeDist a.center (a.atPt u v) ≤ h at near
  change latticeDist 0 (a.atPt u v) = R at radius
  rw [center,dist] at near
  rw [rad] at radius
  have := a.margin
  have e : u = R := by omega
  subst u
  have low : a.y-h ≤ v := by omega
  have high : v ≤ a.y+h := by omega
  let s := a.atPt (R-1) a.y
  have mem : s ∈ a.rim := ⟨a.y,by omega,by omega,rfl⟩
  have step : adjacent a.pin s :=
    adjacent_orientSite (x := (R-2,a.y)) (y := (R-1,a.y))
      (Or.inl ⟨by simp only; rw [show (R:ℤ)-1-(R-2) = 1 by omega,abs_one],rfl⟩) _ _
  have arc := walk_integer_column (T := {(R:ℤ)-1}) (a := R-1) (l := a.y-h) (u := a.y+h)
    (b := a.y) (d := v) rfl (by constructor <;> omega) ⟨low,high⟩
  refine ⟨a.atPt (R-1) v,⟨v,low,high,rfl⟩,?_,adjacent_orientSite (x := (R-1,v)) (y := (R,v))
    (Or.inl ⟨by simp,rfl⟩) _ _⟩
  refine ((Walk.refl (mem_insert a.pin a.rim)).tail step (Or.inr mem)).trans
    (arc.orient_of_mapsTo a.swap a.turn ?_)
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  change x = (R:ℤ)-1 at hx
  subst x
  exact Or.inr ⟨y,hy.1,hy.2,rfl⟩

end Square.Face

theorem patch_wires_general {R h N : ℕ} (hn : N ≤ 6) (a : Fin N → Site) (pos : 1 ≤ h)
    (radius : ∀ i, latticeDist 0 (a i) = R)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i) (a j))
    (margin : ∀ i, min (a i).1.natAbs (a i).2.natAbs + 100*h < R) :
    ∃ (σ : Equiv.Perm (Fin N)) (V : Fin N → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ {q | 0 < hexRad q ∧ latticeDist 0 q < R ∧
        (hexRad q = 1 → q = Clock.neighbor (Fin.castLE hn i))}) ∧
      (∀ i q, q ∈ V i → Walk (V i) (Clock.neighbor (Fin.castLE hn i)) q) ∧
      ∀ i z, z ∈ boxAround (a (σ i)) h → latticeDist 0 z = R → ∃ t ∈ V i, adjacent t z := by
  choose b eq using fun i => Face.represent (radius i) (margin i)
  have gaps : Pairwise fun i j => 100*h < latticeDist (b i).center (b j).center := by
    intro i j ne
    have size := margin i
    rw [eq,eq]
    exact sep ne
  obtain ⟨σ,W,dis,sub,path⟩ := square_tracks hn b pos gaps
  let U (i : Fin N) := W i ∪ (b (σ i)).rim
  let V (i : Fin N) := U i ∩ {q | Walk (U i) (entry hn i) q}
  have off : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j ne
    have size := margin i
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · exact Set.disjoint_left.mp (dis ne) hi hj
    · have h₁ := (sub _ hi).2.1
      have h₂ := ((b _).rim_bounds pos hj).2.1
      omega
    · have h₁ := ((b _).rim_bounds pos hi).2.1
      have h₂ := (sub _ hj).2.1
      omega
    · have g := gaps (σ.injective.ne ne)
      exact Set.disjoint_left.mp (Pivotal.box_disjoint' (u := h+1) (t := h+1) (by omega :
          h+1+(h+1) < latticeDist (b (σ i)).center (b (σ j)).center))
        ((b _).rim_bounds pos hi).1 ((b _).rim_bounds pos hj).1
  refine ⟨σ,V,fun _ _ ne => (off ne).mono inter_subset_left inter_subset_left,?_,
    fun i q hq => Walk.restrict_if_reachable hq.2 (fun _ hw => hw),?_⟩
  · intro i q hq
    have size := margin i
    rcases hq.1 with hq|hq
    · obtain ⟨p,r,s⟩ := sub _ hq
      refine ⟨p,by omega,fun he => ?_⟩
      obtain ⟨j,rfl⟩ := s he
      have ji : j = i := by
        by_contra ne
        exact Set.disjoint_left.mp (dis ne) (path j).1 hq
      subst j
      rfl
    · have g := (b _).rim_bounds pos hq
      exact ⟨by omega,by omega,by omega⟩
  · intro i z near rad
    rw [← eq (σ i)] at near
    obtain ⟨t,mt,walk,adj⟩ := (b _).rim_neighbor pos near rad
    refine ⟨t,⟨Or.inr mt,(Walk.mono subset_union_left (path i)).trans (Walk.mono ?_ walk)⟩,adj⟩
    exact insert_subset (Or.inl (path i).target_mem) subset_union_right

theorem patch_wires {R h : ℕ} (a : Fin 4 → Site) (pos : 1 ≤ h)
    (radius : ∀ i, latticeDist 0 (a i) = R)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i) (a j))
    (margin : ∀ i, min (a i).1.natAbs (a i).2.natAbs + 100*h < R) :
    ∃ (σ : Equiv.Perm (Fin 4)) (V : Fin 4 → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i, V i ⊆ {q | 0 < hexRad q ∧ latticeDist 0 q < R ∧
        (hexRad q = 1 → q = Clock.neighbor (Fin.castLE (by decide : 4 ≤ 6) i))}) ∧
      (∀ i q, q ∈ V i → Walk (V i) (Clock.neighbor (Fin.castLE (by decide : 4 ≤ 6) i)) q) ∧
      ∀ i z, z ∈ boxAround (a (σ i)) h → latticeDist 0 z = R → ∃ t ∈ V i, adjacent t z :=
  patch_wires_general (by decide) a pos radius sep margin

#print axioms patch_wires
end KiwiLean.R404.Triangular.Switch
