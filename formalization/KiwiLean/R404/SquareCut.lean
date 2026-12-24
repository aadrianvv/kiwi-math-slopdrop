import KiwiLean.R404.SquareAccess
import KiwiLean.R404.Dec23ArmPriceReads

/-! Four independent paths inside a square, reserving a one-site rim
for attaching entire intervals of possible contacts. -/

namespace KiwiLean.R404.Triangular.Switch.Square
open Set Wire
variable {R h : ℕ}

theorem square_uncut (a : Fin 4 → Face R h) (pos : 1 ≤ h)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i).center (a j).center)
    (Z : Finset Site) (small : Z.card < 4) :
    ∃ i j, Walk (inner R \ (Z : Set Site)) (start i) (a j).pin := by
  obtain ⟨k,clear⟩ := uncut Z small (fun k => ringAt (12+k.val)) (by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q a b
    change hexRad q = 12+i.val at a
    change hexRad q = 12+j.val at b
    exact ne (Fin.ext (by omega)))
  let m := 12+k.val
  have hm : 12 ≤ m := by unfold m; omega
  have hr : m ≤ 15 := by unfold m; omega
  have size := (a 0).margin
  obtain ⟨i,left⟩ := uncut Z small _ (spoke_disjoint m)
  obtain ⟨j,right⟩ := uncut Z small (fun j => boxAround (a j).center 4) (by
    intro i j ne
    exact Pivotal.box_disjoint' (by have := sep ne; omega))
  obtain ⟨q,hq,w⟩ := access (a j) pos hm hr Z small right
  have smallrad (p : Site) : latticeDist 0 p ≤ hexRad p := by
    rw [latticeDist,sub_zero]
    exact le_max_left _ _
  have sc : Wire.spoke m i ⊆ inner R \ (Z : Set Site) := by
    intro p h
    refine ⟨?_,left p h⟩
    obtain ⟨t,ht,le,rfl⟩ := h
    have e := side_rad (ray i) (Nat.zero_le t)
    refine ⟨by omega,(smallrad _).trans (by omega),fun he => ⟨i,?_⟩⟩
    rw [show t = 1 by omega,corner]
    rfl
  have rc : ringAt m ⊆ inner R \ (Z : Set Site) := by
    intro p h
    refine ⟨?_,clear p h⟩
    change hexRad p = m at h
    exact inside (by omega) ((smallrad _).trans (by omega))
  have mid := walk_ring (r := m) (by omega) (side_rad (ray i) (Nat.zero_le m)) hq
  exact ⟨i,j,(Walk.mono sc (walk_spoke (by omega) i)).trans ((Walk.mono rc mid).trans w)⟩

theorem square_tracks (a : Fin 4 → Face R h) (pos : 1 ≤ h)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i).center (a j).center) :
    ∃ (σ : Equiv.Perm (Fin 4)) (V : Fin 4 → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (∀ i, V i ⊆ inner R) ∧
        ∀ i, Walk (V i) (start i) (a (σ i)).pin := by
  have fin : (inner R).Finite :=
    (finite_boxAround 0 (R-2)).subset fun _ h => h.2.1
  obtain ⟨V,b,c,dis,sub,path⟩ := read_tracks (fun i => (a i).pin)
    (tracks_of_uncut _ fin (square_uncut a pos sep))
  refine ⟨b.symm.trans c,fun i => V (b.symm i),fun _ _ h => dis (b.symm.injective.ne h),
    fun _ => sub _,?_⟩
  intro i
  simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using path (b.symm i)

#print axioms square_tracks
end KiwiLean.R404.Triangular.Switch.Square
