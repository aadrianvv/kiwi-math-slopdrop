import KiwiLean.R412.ConeResult
import KiwiLean.R412.AverageBFS

/-! # R412: the executable base case (a certified predecessor tree) -/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
namespace KiwiLean.R412.Stretch.Cone.Run

variable {X : Type*} [dx : DecidableEq X] (g : Adj X) (v : List X)

def deepest (S : Finset X) (o : X) (r : X → ℕ) :=
  first (fun x => decide (x ∈ S ∧ ∀ u ∈ S, r u ≤ r x)) o v

def parent (S : Finset X) (x : X) (r : X → ℕ) :=
  first (fun y => decide (y ∈ S ∧ g x y = true ∧ r y + 1 = r x)) x v

def bfs (o : X) (r : X → ℕ) : ℕ → Finset X → Result X
  | 0, _ => .leaf
  | n+1, S =>
    let x := deepest v S o r
    if x = o then .leaf else
      .join (bfs o r n (S.erase x)) .leaf (parent g v S x r) x

variable {g v} {G : SimpleGraph X} {o : X} {S : Finset X} {R n : ℕ}

theorem bfs_spec (H : Represents g G) (hv : ∀ i, i ∈ v)
    (L : Layer G S o R) (hn : S.card ≤ n) :
    let a := bfs g v o L.rank n S
    Fit G S o a.graph ∧ (∀ x ∈ S, a.graph.dist x o ≤ L.rank x) ∧ a.steps ≤ 2*S.card := by
  cases Subsingleton.elim (fun a b : X => Classical.propDecidable (a = b)) dx
  induction n generalizing S with
  | zero =>
    have := card_pos.mpr (show S.Nonempty from ⟨_,L.root⟩)
    omega
  | succ n ih =>
    let x := deepest v S o L.rank
    have hx : x ∈ S ∧ ∀ u ∈ S, L.rank u ≤ L.rank x :=
      first_decide (p := fun x => x ∈ S ∧ ∀ u ∈ S, L.rank u ≤ L.rank x)
        hv o (S.exists_max_image L.rank ⟨_,L.root⟩)
    rw [bfs]
    by_cases h : x = o
    · have he (u : X) (hu : u ∈ S) : u = o := by
        by_contra hn
        obtain ⟨y,_,_,hp⟩ := L.prev u hu hn
        have := hx.2 u hu
        rw [h,L.zero] at this
        omega
      have hS : S = {o} := by
        ext u
        rw [mem_singleton]
        exact ⟨he u,fun he' => he' ▸ L.root⟩
      simp only [show deepest v S o L.rank = o from h,ite_true,Result.graph,Result.steps]
      refine ⟨hS ▸ Fit.single G o,fun u hu => ?_,by rw [hS,card_singleton]; decide⟩
      rw [he _ hu,dist_self]
      exact Nat.zero_le _
    let y := parent g v S x L.rank
    have hp : y ∈ S ∧ g x y = true ∧ L.rank y+1 = L.rank x := by
      obtain ⟨z,hz,ha,he⟩ := L.prev x hx.1 h
      exact first_decide (p := fun y => y ∈ S ∧ g x y = true ∧ L.rank y+1=L.rank x)
        hv x ⟨z,hz,(H x z).mpr ha,he⟩
    have ha := (H x y).mp hp.2.1
    have hy : y ∈ S.erase x := mem_erase.mpr ⟨ha.ne.symm,hp.1⟩
    have hs := card_erase_add_one hx.1
    obtain ⟨ht,hd,hc⟩ := ih (L.trim h hx.2) (by omega)
    have hQ := ht.join (Fit.single G x)
      (disjoint_singleton_right.mpr (notMem_erase _ _)) hy ha
    rw [show S.erase x ∪ {x} = S by simp [hx.1]] at hQ
    simp only [ite_eq_right (show deepest v S o L.rank ≠ o from h),Result.graph,Result.steps]
    refine ⟨hQ,?_,?_⟩
    · intro u hu
      by_cases he : u = x
      · have hb := ht.glue_dist (Fit.single G x) hy ha (mem_singleton_self _)
        rw [he]
        rw [dist_self,zero_add,add_comm 1] at hb
        exact hb.trans ((Nat.add_le_add_right (hd y hy) 1).trans_eq hp.2.2)
      have hu' := mem_erase.mpr ⟨he,hu⟩
      exact ((ht.reach _ hu').dist_anti (glue_left ..)).trans (hd u hu')
    change (bfs g v o L.rank n (S.erase x)).steps ≤ _ at hc
    change (bfs g v o L.rank n (S.erase x)).steps + 1 + 1 ≤ _
    omega

#print axioms bfs_spec
end KiwiLean.R412.Stretch.Cone.Run
