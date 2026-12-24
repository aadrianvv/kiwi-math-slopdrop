import KiwiLean.R412.OptimumGuess
import Mathlib.Data.List.Chain

/-!
# R412: two rounds of subdivision are one ordinary subdivision

Reversing the orientation of a gap before its second subdivision
reverses the list of vertices to splice into its containing path.
The splice preserves freshness and unique ownership. Testing an
arbitrary symmetric adjacency relation on the resulting paths is
equivalent to testing it separately on the second-round paths.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing.Diagram.Split

variable {V E Y Z : Type*}

private def weave (f : Y ↪ Z) : (l : List Y) → (Fin (l.length+1) → List Z) → List Z
  | [],k => k 0
  | y::l,k => k 0 ++ f y :: weave f l (fun i => k i.succ)

private theorem weave_iff (f : Y ↪ Z) (l : List Y) (k : Fin (l.length+1) → List Z) (z : Z) :
    z ∈ weave f l k ↔ (∃ y ∈ l, f y = z) ∨ ∃ i, z ∈ k i := by
  induction l with
  | nil => simp [weave]
  | cons y l ih =>
    rw [weave,List.mem_append,List.mem_cons,ih]
    constructor
    · rintro (h|h|h|h)
      · exact .inr ⟨0,h⟩
      · exact .inl ⟨y,List.mem_cons_self ..,h.symm⟩
      · obtain ⟨u,hu,he⟩ := h
        exact .inl ⟨u,List.mem_cons_of_mem _ hu,he⟩
      obtain ⟨i,hi⟩ := h
      exact .inr ⟨i.succ,hi⟩
    rintro (⟨u,hu,h⟩|⟨i,hi⟩)
    · rcases List.mem_cons.mp hu with rfl|hu
      · exact .inr (.inl h.symm)
      exact .inr (.inr (.inl ⟨u,hu,h⟩))
    cases i using Fin.cases with
    | zero => exact .inl hi
    | succ i => exact .inr (.inr (.inr ⟨i,hi⟩))

private theorem weave_simple (f : Y ↪ Z) (l : List Y) (k : Fin (l.length+1) → List Z)
    (hl : l.Nodup) (hk : ∀ i, (k i).Nodup)
    (ht : ∀ i z, z ∈ k i → ∀ y, f y ≠ z)
    (hd : ∀ i j z, z ∈ k i → z ∈ k j → i=j) : (weave f l k).Nodup := by
  induction l with
  | nil => exact hk 0
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.nodup_cons.mp hl
    rw [weave,List.nodup_append,List.nodup_cons]
    refine ⟨hk _,⟨?_,ih (fun i => k i.succ) hl (fun i => hk _) (fun i => ht _)
      (fun i j z h h' => Fin.succ_injective _ (hd _ _ z h h'))⟩,?_⟩
    · intro h
      rcases (weave_iff ..).mp h with ⟨u,hu,he⟩|⟨i,hi⟩
      · exact hy (f.injective he ▸ hu)
      exact ht _ _ hi y rfl
    intro z hz z' hz' he
    subst z'
    rcases List.mem_cons.mp hz' with h|h
    · exact ht _ _ hz y h.symm
    rcases (weave_iff ..).mp h with ⟨u,_,hu⟩|⟨i,hi⟩
    · exact ht _ _ hz u hu
    exact Fin.succ_ne_zero i (hd i.succ 0 z hi hz)

private theorem weave_chain (R : Z → Z → Prop) (f : Y ↪ Z) (a b : Y) (l : List Y)
    (k : Fin (l.length+1) → List Z) :
    (f a :: (weave f l k ++ [f b])).IsChain R ↔
    ∀ i : Fin (l.length+1),
      (f ((a::(l++[b]))[i.val]'(by simp)) ::
        (k i ++ [f ((a::(l++[b]))[i.val+1]'(by simp; omega))])).IsChain R := by
  induction l generalizing a with
  | nil => simp [weave]
  | cons y l ih =>
    rw [weave,List.append_assoc,List.cons_append,List.isChain_cons_split,
      Fin.forall_fin_succ]
    exact and_congr Iff.rfl (ih y (fun i => k i.succ))

variable {H : Diagram V E} {S : H.Split Y} {b : S.Gap → Bool}
    (Q : (S.diagram.turn b).Split Z)

def piece (g : S.Gap) := if b g then (Q.inner g).reverse else Q.inner g

theorem mem_piece (g : S.Gap) (z : Z) : z ∈ (Split.piece Q) g ↔ z ∈ Q.inner g := by
  unfold piece
  split <;> simp

def expanded (e : E) := weave Q.vertex (S.inner e) (fun i => (Split.piece Q) ⟨e,i⟩)

theorem mem_expanded (e : E) (z : Z) :
    z ∈ (Split.expanded Q) e ↔ (∃ y ∈ S.inner e, Q.vertex y = z) ∨ ∃ i, z ∈ Q.inner ⟨e,i⟩ := by
  simp only [expanded,weave_iff,mem_piece]

def flatten : H.Split Z where
  vertex := S.vertex.trans Q.vertex
  inner := (Split.expanded Q)
  simple e := by
    refine weave_simple _ _ _ (S.simple e) ?_ ?_ ?_
    · intro i
      unfold piece
      split
      · exact List.nodup_reverse.mpr (Q.simple _)
      exact Q.simple _
    · exact fun i z hz => Q.fresh _ z (((Split.mem_piece Q) _ _).mp hz)
    intro i j z hi hj
    have hh := Q.disjoint ⟨e,i⟩ ⟨e,j⟩ z (((Split.mem_piece Q) _ _).mp hi) (((Split.mem_piece Q) _ _).mp hj)
    exact eq_of_heq (Sigma.mk.inj hh).2
  fresh e z hz u := by
    rcases ((Split.mem_expanded Q) e z).mp hz with ⟨y,hy,rfl⟩|⟨i,hi⟩
    · exact fun h => S.fresh _ _ hy _ (Q.vertex.injective h)
    exact Q.fresh _ _ hi _
  disjoint e e' z hz hz' := by
    rcases ((Split.mem_expanded Q) e z).mp hz with ⟨y,hy,rfl⟩|⟨i,hi⟩
    · rcases ((Split.mem_expanded Q) e' _).mp hz' with ⟨u,hu,h⟩|⟨i,hi⟩
      · exact S.disjoint _ _ _ hy (Q.vertex.injective h ▸ hu)
      exact (Q.fresh _ _ hi _ rfl).elim
    rcases ((Split.mem_expanded Q) e' z).mp hz' with ⟨u,_,h⟩|⟨j,hj⟩
    · exact (Q.fresh _ _ hi _ h).elim
    exact congrArg Sigma.fst (Q.disjoint _ _ _ hi hj)
  covers z := by
    rcases Q.covers z with ⟨y,rfl⟩|⟨⟨e,i⟩,hi⟩
    · rcases S.covers y with ⟨u,rfl⟩|⟨e,he⟩
      · exact .inl ⟨u,rfl⟩
      exact .inr ⟨e,(Split.mem_expanded Q e _).mpr (.inl ⟨y,he,rfl⟩)⟩
    exact .inr ⟨e,(Split.mem_expanded Q e _).mpr (.inr ⟨i,hi⟩)⟩

private theorem piece_chain (R : Z → Z → Prop) (hr : ∀ x y, R x y ↔ R y x) (g : S.Gap) :
    (Q.vertex (S.diagram.src g) ::
      ((Split.piece Q) g ++ [Q.vertex (S.diagram.dst g)])).IsChain R ↔ (Q.path g).IsChain R := by
  cases hb : b g with
  | false => simp only [path,turn,piece,hb,Bool.false_eq_true,ite_false]
  | true =>
    have he : Q.vertex (S.diagram.src g) ::
        ((Split.piece Q) g ++ [Q.vertex (S.diagram.dst g)]) = (Q.path g).reverse := by
      simp [path,turn,piece,hb]
    rw [he,List.isChain_reverse]
    exact List.IsChain.iff (fun a b => hr b a)

theorem flatten_chain (R : Z → Z → Prop) (hr : ∀ x y, R x y ↔ R y x) :
    (∀ e, ((Split.flatten Q).path e).IsChain R) ↔ ∀ g, (Q.path g).IsChain R := by
  have he (e : E) : ((Split.flatten Q).path e).IsChain R ↔
      ∀ i, (Q.path ⟨e,i⟩).IsChain R := by
    simp_rw [← (Split.piece_chain Q) R hr]
    exact weave_chain R Q.vertex (S.vertex (H.src e)) (S.vertex (H.dst e)) (S.inner e) (fun i => (Split.piece Q) ⟨e,i⟩)
  exact ⟨fun h g => (he g.1).mp (h g.1) g.2,fun h e => (he e).mpr (fun i => h _)⟩

#print axioms flatten
#print axioms flatten_chain
end KiwiLean.R412.Routing.Diagram.Split

/-!
# R412: the printed subdivision is feasible for the same infimum

Parallel gaps can occur several times with the same pair of endpoints
and different orientations. Charge every flattened occurrence by the
smallest original price of that unordered pair. This realizes exactly
the original shortest-path metric with strictly positive lengths,
including in the presence of parallel edges and loops.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 650000
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Markers

namespace Diagram
variable {V E Z X : Type} {H : Diagram V E}

private theorem finite_target [Fintype V] [Fintype E] (S : H.Split Z) :
    Nonempty (Fintype Z) := by
  let ψ : V ⊕ (Σ e, Fin (S.inner e).length) → Z :=
    Sum.elim S.vertex (fun p => (S.inner p.1).get p.2)
  have he : Function.Surjective ψ := by
    intro z
    rcases S.covers z with ⟨v,hv⟩|⟨e,he⟩
    · exact ⟨.inl v,hv⟩
    obtain ⟨i,hi,hz⟩ := List.mem_iff_getElem.mp he
    exact ⟨.inr ⟨e,⟨i,hi⟩⟩,hz⟩
  exact ⟨Fintype.ofSurjective ψ he⟩

private def pairs (F : Net Z) (x y : Z) := {n | F x y n ∨ F y x n}

private def fare (F : Net Z) (x y : Z) : ℕ := sInf (pairs F x y)

private theorem pairs_symm (F : Net Z) (x y : Z) :
    (pairs F x y).Nonempty ↔ (pairs F y x).Nonempty :=
  ⟨fun ⟨n,h⟩ => ⟨n,Or.symm h⟩,fun ⟨n,h⟩ => ⟨n,Or.symm h⟩⟩

private theorem Split.all_edges (S : H.Split Z) (R : Z → Z → Prop) :
    (∀ e, (S.path e).IsChain R) ↔ ∀ g, R (S.diagram.src g) (S.diagram.dst g) := by
  constructor
  · intro h g
    exact List.isChain_pair.mp ((h g.1).infix (S.pair_iff.mpr ⟨g.2,rfl,rfl⟩))
  intro h e
  apply (List.isChain_isInfix (S.path e)).imp
  intro x y he
  obtain ⟨i,rfl,rfl⟩ := S.pair_iff.mp he
  exact h ⟨e,i⟩

private def cheaper (F K : Net Z) :=
  ∀ x y n, F x y n → ∃ m, Walk K x y m ∧ m ≤ n

private theorem compare_walks {F K : Net Z} (h : cheaper F K)
    {x y : Z} {n : ℕ} (p : Walk F x y n) : ∃ m, Walk K x y m ∧ m ≤ n := by
  induction p with
  | stay => exact ⟨_,.stay _,le_rfl⟩
  | step h' => exact h _ _ _ h'
  | rev _ ih =>
    obtain ⟨m,hm,hu⟩ := ih
    exact ⟨m,hm.rev,hu⟩
  | join _ _ ih ih' =>
    obtain ⟨m,hm,hu⟩ := ih
    obtain ⟨n,hn,hv⟩ := ih'
    exact ⟨_,hm.join hn,Nat.add_le_add hu hv⟩

private theorem compare_one {F K : Net Z} (h : cheaper F K) (h' : cheaper K F)
    (x y : Z) : distance K x y ≤ distance F x y := by
  by_cases hn : {n | Walk F x y n}.Nonempty
  · obtain ⟨m,hm,ht⟩ := compare_walks h (Nat.sInf_mem hn)
    exact (Nat.sInf_le (s := {n | Walk K x y n}) hm).trans ht
  have he : {n | Walk K x y n} = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro n hK
    obtain ⟨m,hm,_⟩ := compare_walks h' hK
    exact hn ⟨m,hm⟩
  unfold distance
  rw [he,Nat.sInf_empty]
  exact Nat.zero_le _

variable {F : Net Z}

theorem Realizes.single (hs : H.Realizes F) (hp : Positive F) :
    ∃ (S : H.Split Z) (ℓ : S.Gap → ℕ), (∀ i, 0 < ℓ i) ∧
      ∀ x y, distance (S.diagram.net ℓ) x y = distance F x y := by
  obtain ⟨Y,_,S,b,Q,w,_,rfl⟩ := hs
  let F := Q.diagram.net w
  let P := (Split.flatten Q)
  let c := fun _ : E => fare F
  let K := P.tariff c
  have ht : ∀ e, (P.path e).IsChain (fun x y => (pairs F x y).Nonempty) := by
    apply ((Split.flatten_chain Q) _ (pairs_symm F)).mpr
    apply (Q.all_edges _).mpr
    exact fun i => ⟨w i,.inl ⟨i,rfl,rfl,rfl⟩⟩
  have hk : ∀ x y n, K x y n → F x y n ∨ F y x n := by
    rintro x y n ⟨e,he,rfl⟩
    exact Nat.sInf_mem (List.isChain_pair.mp ((ht e).infix he))
  have hl : Positive K := by
    intro x y n hn
    exact (hk x y n hn).elim (fun h => hp h) (fun h => hp h)
  obtain ⟨ℓ,hℓ,hnet⟩ := P.lengths c hl
  have h₁ : cheaper K F := by
    intro x y n hn
    rcases hk x y n hn with h|h
    · exact ⟨_,.step h,le_rfl⟩
    exact ⟨_,.rev (.step h),le_rfl⟩
  let R := fun x y => ∃ e, [x,y] <:+: P.path e ∨ [y,x] <:+: P.path e
  have hr : ∀ x y, R x y ↔ R y x :=
    fun _ _ => ⟨fun ⟨e,h⟩ => ⟨e,h.symm⟩,fun ⟨e,h⟩ => ⟨e,h.symm⟩⟩
  have h₀ : ∀ g, R (Q.diagram.src g) (Q.diagram.dst g) := by
    apply (Q.all_edges R).mp
    apply ((Split.flatten_chain Q) R hr).mp
    exact fun e => (List.isChain_isInfix (P.path e)).imp (fun _ _ h => ⟨e,.inl h⟩)
  have h₂ : cheaper F K := by
    rintro x y n ⟨g,rfl,rfl,rfl⟩
    obtain ⟨e,he|he⟩ := h₀ g
    · exact ⟨_,.step ⟨e,he,rfl⟩,Nat.sInf_le
        (s := pairs F _ _) (.inl ⟨g,rfl,rfl,rfl⟩)⟩
    exact ⟨_,.rev (.step ⟨e,he,rfl⟩),Nat.sInf_le
      (s := pairs F _ _) (.inr ⟨g,rfl,rfl,rfl⟩)⟩
  refine ⟨P,ℓ,hℓ,fun x y => ?_⟩
  rw [hnet]
  exact le_antisymm (compare_one h₂ h₁ x y) (compare_one h₁ h₂ x y)

theorem Realizes.admissible [Fintype V] [Fintype E] (hs : H.Realizes F)
    (hp : Positive F) {G : SimpleGraph X} {f : X → Z} (hf : Function.Injective f)
    {q : ℝ} (hh : ∀ x y, gd G x y ≤ distance F (f x) (f y) ∧
      (distance F (f x) (f y) : ℝ) ≤ q * gd G x y) : H.Admits G q := by
  obtain ⟨S,ℓ,hl,he⟩ := hs.single hp
  obtain ⟨ft⟩ := finite_target S
  refine ⟨Z,ft,S,fun i => ℓ i,⟨f,hf⟩,1,zero_lt_one,fun i => Nat.cast_pos.mpr (hl i),?_⟩
  intro x y
  rw [integer_eq,he,one_mul]
  exact hh x y

#print axioms Realizes.single
#print axioms Realizes.admissible
end Diagram
end KiwiLean.R412.Routing
