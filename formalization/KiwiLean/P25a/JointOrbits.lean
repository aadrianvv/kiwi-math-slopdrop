import KiwiLean.R418.FiniteInvariantFormulas
import KiwiLean.R418.PointwisePermutationClosure
import Mathlib.Order.Ideal

/-! A common back-and-forth argument for supported and residual actions.
The groups in a directed family may have infinitely many orbits on the ambient
set. Only the joint orbit test on tuples in the specified part must be finite. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

abbrev GroupOn (α : Type*) := Subgroup (Equiv.Perm α)
variable {α ι : Type*} {X : Set α} {s : Set (GroupOn α)}

def Moves (H : GroupOn α) (x y : ι → X) : Prop :=
  ∃ g ∈ H, ∀ i, g (x i) = (y i).val

def joint (s : Set (GroupOn α)) (X : Set α) (ι : Type*) : Setoid (ι → X) where
  r x y := ∀ H ∈ s, Moves H x y
  iseqv := by
    constructor
    · exact fun _ H _ => ⟨1,H.one_mem,fun _ => rfl⟩
    · intro x y h H hh
      obtain ⟨g,hg,e⟩ := h H hh
      exact ⟨g⁻¹,H.inv_mem hg,fun i => by rw [← e i]; simp⟩
    · intro x y z h k H hh
      obtain ⟨g,hg,e⟩ := h H hh
      obtain ⟨f,hf,d⟩ := k H hh
      exact ⟨f*g,H.mul_mem hf hg,fun i => (congrArg f (e i)).trans (d i)⟩

def JointFinite (s : Set (GroupOn α)) (X : Set α) : Prop :=
  ∀ n : ℕ, Finite (Quotient (joint s X (Fin n)))

theorem JointFinite.arbitrary (h : JointFinite s X) (ι : Type*) [Finite ι] :
    Finite (Quotient (joint s X ι)) := by
  classical
  let e := Finite.equivFin ι
  let : Finite (Quotient (joint s X (Fin (Nat.card ι)))) := h _
  let f := Quotient.map (sa := joint s X (Fin (Nat.card ι))) (sb := joint s X ι)
    (fun x => x ∘ e) (by
      intro x y m H hH
      obtain ⟨g,hg,hxy⟩ := m H hH
      exact ⟨g,hg,fun i => hxy (e i)⟩)
  apply Finite.of_surjective f
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine ⟨Quotient.mk _ (x ∘ e.symm),?_⟩
    change Quotient.mk _ ((x ∘ e.symm) ∘ e) = _
    exact congrArg (Quotient.mk _) (funext fun i => congrArg x (e.symm_apply_apply i))

structure Approximation (s : Set (GroupOn α)) (X : Set α) : Prop where
  nonempty : s.Nonempty
  directed : DirectedOn (· ≥ ·) s
  closed : ∀ H ∈ s, finiteAgreementClosure H = H
  stable : ∀ H ∈ s, ∀ g ∈ H, ∀ x ∈ X, g x ∈ X
  exterior : ∀ T : Finset α, (∀ a ∈ T, a ∉ X) →
    ∃ H ∈ s, ∀ g ∈ H, ∀ a ∈ T, g a = a
  finite : JointFinite s X

namespace Approximation

theorem lower (h : Approximation s X) {τ : Type*} [Finite τ] (f : τ → GroupOn α)
    (hf : ∀ i, f i ∈ s) : ∃ K ∈ s, ∀ i, K ≤ f i := by
  let : Nonempty s := h.nonempty.to_subtype
  have d : Directed (· ≥ ·) (Subtype.val : s → GroupOn α) := by
    intro i j
    obtain ⟨k,hk,h1,h2⟩ := h.directed i i.property j j.property
    exact ⟨⟨k,hk⟩,h1,h2⟩
  obtain ⟨k,hk⟩ := d.finite_le (fun i => ⟨f i,hf i⟩)
  exact ⟨k,k.property,hk⟩

/-- A single member of the family suffices to test extension by one point
once the other entries of the target tuple are fixed. -/
theorem extend (h : Approximation s X) [Finite ι] {x y : ι → X}
    (m : (joint s X ι).r x y) (a : X) :
    ∃ b : X, ∀ H ∈ s, ∃ g ∈ H, (∀ i, g (x i) = (y i).val) ∧ g a = b.val := by
  classical
  by_contra! no
  choose H mem bad using no
  let t (b : X) : Option ι → X := fun i => i.elim b y
  let c (b : X) := Quotient.mk (joint s X (Option ι)) (t b)
  let : Finite (Quotient (joint s X (Option ι))) := h.finite.arbitrary _
  choose rep eq using (fun i : Set.range c => i.property)
  obtain ⟨K,hK,le⟩ := h.lower (fun i => H (rep i)) (fun _ => mem _)
  obtain ⟨g,hg,e⟩ := m K hK
  let b : X := ⟨g a,h.stable K hK g hg a a.property⟩
  let i : Set.range c := ⟨c b,b,rfl⟩
  have r : (joint s X (Option ι)).r (t b) (t (rep i)) :=
    Quotient.exact (eq i).symm
  obtain ⟨f,hf,d⟩ := r (H (rep i)) (mem _)
  exact bad (rep i) (f*g) ((H _).mul_mem hf (le i hg))
    (fun j => (congrArg f (e j)).trans (d (some j))) (d none)

private def fits (s : Set (GroupOn α)) (X : Set α) (F : Finset (X × X)) : Prop :=
  ∀ H ∈ s, ∃ g ∈ H, ∀ p ∈ F, g p.1.val = p.2.val

private abbrev Piece (s : Set (GroupOn α)) (X : Set α) :=
  {F : Finset (X × X) // fits s X F}

private theorem forth (h : Approximation s X) (F : Piece s X) (a : X) :
    ∃ B : Piece s X, F ≤ B ∧ ∃ b, (a,b) ∈ B.val := by
  classical
  have move : (joint s X F.val).r (fun p => p.val.1) (fun p => p.val.2) := by
    intro H hH
    obtain ⟨g,hg,e⟩ := F.property H hH
    exact ⟨g,hg,fun p => e _ p.property⟩
  obtain ⟨b,hb⟩ := h.extend move a
  refine ⟨⟨insert (a,b) F.val,?_⟩,subset_insert _ _,b,mem_insert_self ..⟩
  intro H hH
  obtain ⟨g,hg,e,d⟩ := hb H hH
  refine ⟨g,hg,?_⟩
  intro p hp
  rcases mem_insert.mp hp with rfl|hp
  · exact d
  · exact e ⟨p,hp⟩

private theorem back (h : Approximation s X) (F : Piece s X) (a : X) :
    ∃ B : Piece s X, F ≤ B ∧ ∃ b, (b,a) ∈ B.val := by
  classical
  have move : (joint s X F.val).r (fun p => p.val.1) (fun p => p.val.2) := by
    intro H hH
    obtain ⟨g,hg,e⟩ := F.property H hH
    exact ⟨g,hg,fun p => e _ p.property⟩
  obtain ⟨b,hb⟩ := h.extend ((joint ..).symm move) a
  refine ⟨⟨insert (b,a) F.val,?_⟩,subset_insert _ _,b,mem_insert_self ..⟩
  intro H hH
  obtain ⟨g,hg,e,d⟩ := hb H hH
  refine ⟨g⁻¹,H.inv_mem hg,?_⟩
  intro p hp
  apply g.symm_apply_eq.mpr
  rcases mem_insert.mp hp with rfl|hp
  · exact d.symm
  · exact (e ⟨p,hp⟩).symm

private theorem exhaust [Countable α] (h : Approximation s X) (F : Piece s X) :
    ∃ u : ℕ → Piece s X, Monotone u ∧ u 0 = F ∧
      ∀ a : X, ∃ n b c, (a,b) ∈ (u n).val ∧ (c,a) ∈ (u n).val := by
  classical
  let : Encodable X := Encodable.ofCountable _
  let D (a : X) : Order.Cofinal (Piece s X) :=
    ⟨{ B | ∃ b c, (a,b) ∈ B.val ∧ (c,a) ∈ B.val },by
      intro A
      obtain ⟨B,hB,b,hb⟩ := h.forth A a
      obtain ⟨C,hC,c,hc⟩ := h.back B a
      exact ⟨C,⟨b,c,(show B.val ⊆ C.val from hC) hb,hc⟩,hB.trans hC⟩⟩
  exact ⟨Order.sequenceOfCofinals F D,Order.sequenceOfCofinals.monotone ..,rfl,
    fun a => ⟨_,Order.sequenceOfCofinals.encode_mem F D a⟩⟩

/-- Countability and closedness upgrade all simultaneous finite tests to
a single permutation in all the groups, supported in the specified part. -/
theorem realize [Countable α] (h : Approximation s X) [Finite ι] {x y : ι → X}
    (m : (joint s X ι).r x y) :
    ∃ g : Equiv.Perm α, (∀ H ∈ s, g ∈ H) ∧ (∀ a ∉ X, g a = a) ∧
      ∀ i, g (x i) = (y i).val := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  let F : Piece s X := ⟨univ.image (fun i => (x i,y i)),by
    intro H hH
    obtain ⟨g,hg,e⟩ := m H hH
    refine ⟨g,hg,?_⟩
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact e i⟩
  obtain ⟨u,mono,base,all⟩ := h.exhaust F
  choose n f d hf hd using all
  have eq {a b : X} {k : ℕ} (hmem : (a,b) ∈ (u k).val) : f a = b := by
    obtain ⟨H,hH⟩ := h.nonempty
    obtain ⟨g,_,e⟩ := (u (max (n a) k)).property H hH
    exact Subtype.ext ((e (a,f a) (mono (le_max_left ..) (hf a))).symm.trans
      (e (a,b) (mono (le_max_right ..) hmem)))
  have inj : Function.Injective f := by
    intro a b hab
    obtain ⟨H,hH⟩ := h.nonempty
    obtain ⟨g,_,e⟩ := (u (max (n a) (n b))).property H hH
    exact Subtype.ext (g.injective ((e (a,f a) (mono (le_max_left ..) (hf a))).trans
      ((congrArg Subtype.val hab).trans (e (b,f b) (mono (le_max_right ..) (hf b))).symm)))
  let e : Equiv.Perm X := Equiv.ofBijective f ⟨inj,fun a => ⟨d a,eq (hd a)⟩⟩
  let g : Equiv.Perm α := Equiv.Perm.ofSubtype e
  have same (a : X) : g a = (f a).val := Equiv.Perm.ofSubtype_apply_coe e a
  have out (a : α) (ha : a ∉ X) : g a = a :=
    Equiv.Perm.ofSubtype_apply_of_not_mem e ha
  refine ⟨g,?_,out,fun i => (same _).trans (congrArg Subtype.val (eq (k := 0) ?_))⟩
  · intro H hH
    rw [← h.closed H hH]
    intro T
    obtain ⟨K,hK,fix⟩ := h.exterior {a ∈ T | a ∉ X} (fun _ ha => (mem_filter.mp ha).2)
    obtain ⟨L,hL,h1,h2⟩ := h.directed H hH K hK
    let N (a : T) := if ha : a.val ∈ X then n ⟨a.val,ha⟩ else 0
    obtain ⟨k,hk⟩ := Finite.exists_le N
    obtain ⟨r,hr,move⟩ := (u k).property L hL
    refine ⟨r,h1 hr,?_⟩
    intro a ha
    by_cases hax : a ∈ X
    · let b : X := ⟨a,hax⟩
      have nb : n b ≤ k := by simpa [N,hax,b] using hk ⟨a,ha⟩
      exact (move (b,f b) (mono nb (hf b))).trans (same b).symm
    · exact (fix r (h2 hr) a (mem_filter.mpr ⟨ha,hax⟩)).trans (out a hax).symm
  · rw [base]
    exact mem_image_of_mem (fun j => (x j,y j)) (mem_univ i)

end Approximation
#print axioms Approximation.realize
end KiwiLean.P25a
