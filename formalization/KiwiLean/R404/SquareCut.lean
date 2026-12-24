import KiwiLean.R404.SquareAccess
import KiwiLean.R404.Dec23ArmPriceReads

/-! Independent paths inside a square, reserving a one-site rim
for attaching entire intervals of possible contacts. -/

namespace KiwiLean.R404.Triangular.Switch.Square
open Set Wire
variable {R h N : ℕ} (hn : N ≤ 6)

theorem square_uncut (a : Fin N → Face R h) (pos : 1 ≤ h)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i).center (a j).center)
    (Z : Finset Site) (small : Z.card < N) :
    ∃ i j, Walk (inner hn R \ (Z : Set Site)) (entry hn i) (a j).pin := by
  obtain ⟨k,clear⟩ := uncut Z small (fun k => ringAt (12+k.val)) (by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro q a b
    change hexRad q = 12+i.val at a
    change hexRad q = 12+j.val at b
    exact ne (Fin.ext (by omega)))
  let m := 12+k.val
  have hm : 12 ≤ m := by unfold m; omega
  have hr : m ≤ 17 := by unfold m; omega
  have size := (a k).margin
  obtain ⟨i,left⟩ := uncut Z small (fun i => Wire.spoke m (Fin.castLE hn i))
    (fun _ _ ne => spoke_disjoint m (fun e => ne (Fin.ext (congrArg (@Fin.val 6) e))))
  obtain ⟨j,right⟩ := uncut Z small (fun j => boxAround (a j).center 6) (by
    intro i j ne
    exact Pivotal.box_disjoint' (by have := sep ne; omega))
  obtain ⟨q,hq,w⟩ := access hn (a j) pos hm hr Z small right
  have smallrad (p : Site) : latticeDist 0 p ≤ hexRad p := by
    rw [latticeDist,sub_zero]
    exact le_max_left _ _
  have sc : Wire.spoke m (Fin.castLE hn i) ⊆ inner hn R \ (Z : Set Site) := by
    intro p h
    refine ⟨?_,left p h⟩
    obtain ⟨t,ht,le,rfl⟩ := h
    have e := side_rad (Fin.castLE hn i) (Nat.zero_le t)
    refine ⟨by omega,(smallrad _).trans (by omega),fun he => ⟨i,?_⟩⟩
    rw [show t = 1 by omega,corner]
    rfl
  have rc : ringAt m ⊆ inner hn R \ (Z : Set Site) := by
    intro p h
    refine ⟨?_,clear p h⟩
    change hexRad p = m at h
    exact inside hn (by omega) ((smallrad _).trans (by omega))
  have mid := walk_ring (r := m) (by omega) (side_rad (Fin.castLE hn i) (Nat.zero_le m)) hq
  exact ⟨i,j,(Walk.mono sc (walk_spoke (by omega) (Fin.castLE hn i))).trans ((Walk.mono rc mid).trans w)⟩

theorem square_tracks (a : Fin N → Face R h) (pos : 1 ≤ h)
    (sep : Pairwise fun i j => 100*h < latticeDist (a i).center (a j).center) :
    ∃ (σ : Equiv.Perm (Fin N)) (V : Fin N → Set Site),
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧ (∀ i, V i ⊆ inner hn R) ∧
        ∀ i, Walk (V i) (entry hn i) (a (σ i)).pin := by
  have fin : (inner hn R).Finite :=
    (finite_boxAround 0 (R-2)).subset fun _ h => h.2.1
  obtain ⟨V,b,c,dis,sub,path⟩ := read_tracks (entry hn) (fun i => (a i).pin)
    (tracks_of_uncut _ _ fin (square_uncut hn a pos sep))
  refine ⟨b.symm.trans c,fun i => V (b.symm i),fun _ _ h => dis (b.symm.injective.ne h),
    fun _ => sub _,?_⟩
  intro i
  simpa only [Equiv.apply_symm_apply,Equiv.trans_apply] using path (b.symm i)

#print axioms square_tracks
end KiwiLean.R404.Triangular.Switch.Square
