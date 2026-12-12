module

public import KiwiLean.R052.Replace
public import KiwiLean.R052.Local

@[expose] public section

/-! R052. Once the points of each small hull can be recovered using a single
generator and fixed anchors, growth is linear. Replacing vertices by new points
in the intervening hulls then decreases the linear coefficient. -/

open Finset
namespace KiwiLean.R052

variable {α : Type*} [DecidableEq α] {P : Finset α} {q : ℕ} (H : Hull P q)

/-- In an ordered block W, any small set can be replaced by one of its members
and a fixed set of anchors E when witnessing a given point of its hull. -/
def Localized (X : Finset α) (t : ℕ) :=
  ∃ E W : Finset α, E ∪ W ⊆ X ∧ E.card ≤ 2*q ∧ W.card = t ∧
    (∀ x ∈ W, x ∉ H.cl ((E ∪ W).erase x)) ∧ Occupied H W ∧
    ∀ T ⊆ W, T.card ≤ q → ∀ y ∈ H.cl T, ∃ x ∈ T, y ∈ H.cl (insert x E)

/-- Uniform counts force independence on small sets. One redundant point
would make every point of the large set lie in the same small hull. -/
theorem independent_of_uniform {X : Finset α} {l b : ℕ} (xp : X ⊆ P)
    (large : b < X.card) (bound : ∀ T ⊆ X, T.card ≤ l → (H.cl T).card ≤ b)
    (u : Uniform (fun T => (H.cl T).card) X l)
    {S : Finset α} (sx : S ⊆ X) (sl : S.card ≤ l) :
    ∀ x ∈ S, x ∉ H.cl (S.erase x) := by
  intro x hx red
  let T := S.erase x
  have tx : T ⊆ X := (erase_subset ..).trans sx
  have eq : H.cl S ⊆ H.cl T := by
    apply H.trans
    intro a ha
    by_cases h : a = x
    · subst a; exact red
    exact H.ext (tx.trans xp) (mem_erase.mpr ⟨h,ha⟩)
  have incl : X ⊆ H.cl T := by
    intro y hy
    by_cases h : y ∈ T
    · exact H.ext (tx.trans xp) h
    have i := insert_subset hy tx
    have e := u S sx _ i (by
      rw [card_insert_of_notMem h]
      exact (card_erase_add_one hx).symm) sl
    dsimp only at e
    have same := eq_of_subset_of_card_le (H.mono (subset_insert y T))
      (e.ge.trans (card_le_card eq))
    rw [same]
    exact H.ext (i.trans xp) (mem_insert_self ..)
  exact large.not_ge ((card_le_card incl).trans (bound _ tx (card_erase_le.trans sl)))

theorem linear_of_localized {X : Finset α} {t r C : ℕ}
    (loc : Localized H X t) (growth : Growth H X r C) :
    ∃ W ⊆ X, W.card = t ∧ Growth H W 1 (C*(2*q+1)^r) := by
  obtain ⟨E,W,sub,ec,wc,_,_,lift⟩ := loc
  have wx := subset_union_right.trans sub
  have ex := subset_union_left.trans sub
  refine ⟨W,wx,wc,?_⟩
  intro S sw _
  have incl : H.cl S ⊆ S.biUnion (fun x => H.cl (insert x E)) := by
    intro y hy
    obtain ⟨T,ts,tc,ty⟩ := H.small S y hy
    obtain ⟨x,hx,mem⟩ := lift T (ts.trans sw) tc y ty
    exact mem_biUnion.mpr ⟨x,ts hx,mem⟩
  calc
    _ ≤ _ := card_le_card incl
    _ ≤ ∑ x ∈ S, (H.cl (insert x E)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ S, C*(2*q+1)^r := by
      apply sum_le_sum
      intro x hx
      exact (growth _ (insert_subset (wx (sw hx)) ex) (insert_nonempty ..)).trans
        (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
          ((card_insert_le ..).trans (Nat.add_le_add_right ec 1)) _))
    _ = _ := by simp [Nat.mul_comm]

def AffineGrowth (X : Finset α) (C D : ℕ) :=
  ∀ S ⊆ X, S.Nonempty → (H.cl S).card ≤ C*S.card + D

/-- Each new point can use one old vertex. All those vertices disappear
from the new hull, so we gain one unit in the slope, at a bounded fixed cost. -/
theorem decrease_slope {X : Finset α} {m C D : ℕ} {f : α → ℕ}
    (ord : OrderedHull H f) (xp : X ⊆ P)
    (loc : Localized H X (q*m)) (growth : AffineGrowth H X (C+1) D) :
    ∃ Y ⊆ P, Y.card = m ∧ AffineGrowth H Y C ((C+1)*(2*q)+D) := by
  classical
  obtain ⟨E,W,sub,ec,wc,ind,occ,lift⟩ := loc
  have wp := (subset_union_right.trans sub).trans xp
  have wi : ∀ x ∈ W, x ∉ H.cl (W.erase x) :=
    fun x hx h => ind x hx (H.mono (erase_subset_erase x subset_union_right) h)
  obtain ⟨Y,yp,yc,dis,witness⟩ := replacement H ord wp wi occ lift wc.ge
  refine ⟨Y,yp,yc,?_⟩
  intro S sy pos
  choose v hv hm using fun y : S => witness y.val (sy y.property)
  let B := univ.image v
  have bw : B ⊆ W := image_subset_iff.mpr (fun i _ => hv i)
  have bc : B.card ≤ S.card := card_image_le.trans (by simp)
  have nb : B.Nonempty := by
    obtain ⟨x,hx⟩ := pos
    exact ⟨v ⟨x,hx⟩,mem_image_of_mem _ (mem_univ _)⟩
  have bx : E ∪ B ⊆ X := (union_subset_union Subset.rfl bw).trans sub
  have small : S ⊆ H.cl (E ∪ B) := by
    intro y hy
    let i : S := ⟨y,hy⟩
    exact H.mono (insert_subset (mem_union_right _ (mem_image_of_mem v (mem_univ i)))
      subset_union_left) (hm i)
  have sep : Disjoint B (H.cl S) := by
    refine disjoint_left.mpr ?_
    intro x hx hs
    apply ord.extreme _ (sub.trans xp) x (mem_union_right _ (bw hx)) (ind x (bw hx))
    apply H.mono _ hs
    intro y hy
    exact mem_erase.mpr ⟨fun e => disjoint_left.mp dis (sy hy) (e.symm ▸ bw hx),
      H.mono (union_subset_union Subset.rfl bw) (small hy)⟩
  have ub := growth _ bx (nb.mono subset_union_right)
  have lower : B.card + (H.cl S).card ≤ (H.cl (E ∪ B)).card := by
    rw [← card_union_of_disjoint sep]
    exact card_le_card (union_subset (subset_union_right.trans (H.ext (bx.trans xp))) (H.trans small))
  have sz := Nat.mul_le_mul_left (C+1)
    ((card_union_le E B).trans (Nat.add_le_add_right ec B.card))
  rw [Nat.mul_add, Nat.add_mul C 1 B.card,one_mul] at sz
  have := Nat.mul_le_mul_left C bc
  omega

end KiwiLean.R052
