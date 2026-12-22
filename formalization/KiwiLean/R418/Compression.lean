import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Push

/-! Finite connected-patch compression, the combinatorial heart of R418 §5.
The hypothesis `Transfers` is the output of the separate model-theoretic transfer lemma;
this file does not establish that hypothesis for all oligomorphic actions. -/
namespace KiwiLean.R418

open Set

variable {α : Type*}

/-- On any prescribed finite set of points, transport the points in S into T and
fix all points outside S. The permitted transport is an element of G. -/
def Transfers (G : Subgroup (Equiv.Perm α)) (S T : Set α) : Prop :=
  ∀ W : Finset α, ∃ g ∈ G, ∀ x ∈ W, (x ∈ S → g x ∈ T) ∧ (x ∉ S → g x = x)

/-- Edges of the finite patch-intersection graph. -/
def PatchEdge (F : Finset (Set α)) (S T : Set α) : Prop :=
  S ∈ F ∧ T ∈ F ∧ (S ∩ T).Nonempty

def PatchConnected (F : Finset (Set α)) : Prop :=
  ∀ S ∈ F, ∀ T ∈ F, Relation.ReflTransGen (PatchEdge F) S T

lemma edge_ne_of_two {F : Finset (Set α)} (hF : PatchConnected F)
    {S T : Set α} (hS : S ∈ F) (hT : T ∈ F) (hne : S ≠ T) :
    ∃ P Q, P ≠ Q ∧ PatchEdge F P Q := by
  have h := hF S hS T hT
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail b c hab hbc ih =>
    by_cases hne' : b = c
    · subst c; exact ih hbc.1 hne
    · exact ⟨b, c, hne', hbc⟩

lemma image_patch_connected {F F' : Finset (Set α)} (hF : PatchConnected F)
    (φ : Set α → Set α)
    (hsurj : ∀ Q ∈ F', ∃ P ∈ F, φ P = Q)
    (hedge : ∀ P Q, PatchEdge F P Q →
      φ P = φ Q ∨ PatchEdge F' (φ P) (φ Q)) : PatchConnected F' := by
  intro S hS T hT
  obtain ⟨P, hP, rfl⟩ := hsurj S hS
  obtain ⟨Q, hQ, rfl⟩ := hsurj T hT
  exact Relation.ReflTransGen.lift' (p := PatchEdge F') φ (fun x y hxy => by
    change Relation.ReflTransGen (PatchEdge F') (φ x) (φ y)
    rcases hedge x y hxy with e | e
    · rw [e]
    · exact Relation.ReflTransGen.single e) P Q (hF P hP Q hQ)


/-- The oriented contraction step from R418, Lemma 4. Every edge is witnessed
by a selected point; transfer all selected points in one operation. -/
lemma contract {G : Subgroup (Equiv.Perm α)} {patches : Set (Set α)}
    (hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches)
    {F : Finset (Set α)} (hF : PatchConnected F)
    (hpatch : ∀ P ∈ F, P ∈ patches)
    {U D : Finset α}
    (hcover : ∀ x ∈ U, ∃ P ∈ F, x ∈ P)
    (hD : ∀ P ∈ F, ∀ d ∈ D, d ∉ P)
    {S T : Set α} (hST : PatchEdge F S T) (hne : S ≠ T)
    (htr : Transfers G S T) :
    ∃ (F' : Finset (Set α)) (g : Equiv.Perm α),
      g ∈ G ∧ F'.Nonempty ∧ F'.card < F.card ∧ PatchConnected F' ∧
      (∀ P ∈ F', P ∈ patches) ∧
      (∀ x ∈ U, ∃ P ∈ F', g x ∈ P) ∧
      (∀ P ∈ F', ∀ d ∈ D, d ∉ P) ∧
      (∀ d ∈ D, g d = d) := by
  classical
  let E := (F.product F).filter (fun pq => (pq.1 ∩ pq.2).Nonempty)
  let w : Set α × Set α → α := fun pq =>
    if h : (pq.1 ∩ pq.2).Nonempty then h.some else hST.2.2.some
  let W := (U ∪ D) ∪ E.image w
  obtain ⟨g, hg, hmove⟩ := htr W
  let φ : Set α → Set α := fun P => if P = S ∨ P = T then T else g '' P
  let F' := F.image φ
  have hφS : φ S = T := by simp [φ]
  have hφT : φ T = T := by simp [φ]
  have hφmem : ∀ P ∈ F, φ P ∈ F' := fun P hP => Finset.mem_image_of_mem φ hP
  have hφW : ∀ P : Set α, ∀ x ∈ W, x ∈ P → g x ∈ φ P := by
    intro P x hx hxP
    by_cases hPS : P = S
    · subst P; rw [hφS]; exact (hmove x hx).1 hxP
    by_cases hPT : P = T
    · subst P; rw [hφT]
      by_cases hxS : x ∈ S
      · exact (hmove x hx).1 hxS
      · rw [(hmove x hx).2 hxS]; exact hxP
    · simpa [φ, hPS, hPT] using hxP
  have hdFix : ∀ d ∈ D, g d = d := by
    intro d hd
    exact (hmove d (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hd))))).2
      (hD S hST.1 d hd)
  refine ⟨F', g, hg, ⟨T, hφS ▸ hφmem S hST.1⟩, ?_, ?_, ?_, ?_, ?_, hdFix⟩
  · apply lt_of_le_of_ne (Finset.card_image_le)
    intro heq
    have hinj := Finset.card_image_iff.mp heq
    exact hne (hinj hST.1 hST.2.1 (hφS.trans hφT.symm))
  · apply image_patch_connected hF φ
    · intro P hP
      exact Finset.mem_image.mp hP
    · intro P Q hedge
      right
      have he : (P,Q) ∈ E := by
        simp [E, hedge.1, hedge.2.1, hedge.2.2]
      have hw : w (P,Q) ∈ P ∩ Q := by
        simp only [w, hedge.2.2, dite_true]
        exact hedge.2.2.some_mem
      have hW : w (P,Q) ∈ W :=
        Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem w he))
      exact ⟨hφmem P hedge.1, hφmem Q hedge.2.1,
        ⟨g (w (P,Q)), hφW P _ hW hw.1, hφW Q _ hW hw.2⟩⟩
  · intro P hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    by_cases h : Q = S ∨ Q = T
    · simpa [φ, h] using hpatch T hST.2.1
    · simpa [φ, h] using hinv g hg Q (hpatch Q hQ)
  · intro x hx
    obtain ⟨P, hP, hxP⟩ := hcover x hx
    exact ⟨φ P, hφmem P hP, hφW P x
      (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hx)))) hxP⟩
  · intro P hP d hd
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    by_cases h : Q = S ∨ Q = T
    · simpa [φ, h] using hD T hST.2.1 d hd
    · intro hmem
      obtain ⟨x, hxQ, hxd⟩ := (show d ∈ g '' Q by simpa [φ, h] using hmem)
      have hxd' : x = d := g.injective (hxd.trans (hdFix d hd).symm)
      exact hD Q hQ d hd (hxd' ▸ hxQ)

/-- A finite connected cover of data by patches can be compressed into a single
patch while fixing prescribed points outside the cover. No global splitting of
stabilizers is needed. This is precisely the finite compression statement in
R418 Lemma 4 after a finite cover is chosen. -/
theorem finite_connected_compression (G : Subgroup (Equiv.Perm α))
    (patches : Set (Set α))
    (hinv : ∀ g ∈ G, ∀ P ∈ patches, g '' P ∈ patches)
    (htransfer : ∀ S T, S ∈ patches → T ∈ patches → (S ∩ T).Nonempty →
      Transfers G S T ∨ Transfers G T S)
    (F : Finset (Set α)) (hFne : F.Nonempty) (hF : PatchConnected F)
    (hpatch : ∀ P ∈ F, P ∈ patches) (U D : Finset α)
    (hcover : ∀ x ∈ U, ∃ P ∈ F, x ∈ P)
    (hD : ∀ P ∈ F, ∀ d ∈ D, d ∉ P) :
    ∃ (P : Set α) (g : Equiv.Perm α), P ∈ patches ∧ g ∈ G ∧
      (∀ x ∈ U, g x ∈ P) ∧ (∀ d ∈ D, d ∉ P) ∧ (∀ d ∈ D, g d = d) := by
  classical
  induction hn : F.card using Nat.strong_induction_on generalizing F U with
  | h n ih =>
    obtain ⟨S, hS⟩ := hFne
    by_cases hall : ∀ T ∈ F, S = T
    · refine ⟨S, 1, hpatch S hS, G.one_mem, ?_, hD S hS, by simp⟩
      intro x hx
      obtain ⟨T, hT, hxT⟩ := hcover x hx
      simpa [← hall T hT] using hxT
    · push Not at hall
      obtain ⟨T, hT, hne⟩ := hall
      obtain ⟨A,B,hABne,hAB⟩ := edge_ne_of_two hF hS hT hne
      have hBA : PatchEdge F B A := ⟨hAB.2.1, hAB.1, by simpa [Set.inter_comm] using hAB.2.2⟩
      obtain ⟨F',g,hg,hne',hcard,hconn,hpatch',hcov',hD',hfix⟩ :=
        (htransfer A B (hpatch A hAB.1) (hpatch B hAB.2.1) hAB.2.2).elim
          (fun ht => contract hinv hF hpatch hcover hD hAB hABne ht)
          (fun ht => contract hinv hF hpatch hcover hD hBA hABne.symm ht)
      have hnewcov : ∀ y ∈ U.image g, ∃ P ∈ F', y ∈ P := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        exact hcov' x hx
      obtain ⟨P,k,hP,hk,hkU,hkD,hkfix⟩ := ih F'.card (hn ▸ hcard) F' hne' hconn hpatch'
        (U.image g) hnewcov hD' rfl
      refine ⟨P,k*g,hP,G.mul_mem hk hg,?_,hkD,?_⟩
      · intro x hx
        simpa using hkU (g x) (Finset.mem_image_of_mem g hx)
      · intro d hd
        change k (g d) = d
        rw [hfix d hd, hkfix d hd]

end KiwiLean.R418
