import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic.NormNum

/-! Geometry of the parameterized clique blow-up of a binary cube (Wave 2.5). -/
namespace KiwiLean.Wave2_5CubeGraph

open Finset SimpleGraph

abbrev Vertex (k m : ℕ) := (Fin k → Bool) × Fin m

def flip {k : ℕ} (a : Fin k → Bool) (i : Fin k) : Fin k → Bool :=
  Function.update a i (!a i)

theorem hamming_flip {k : ℕ} (a : Fin k → Bool) (i : Fin k) :
    hammingDist a (flip a i) = 1 := by
  have E : (univ.filter fun j => a j ≠ flip a i j) = {i} := by
    apply Finset.ext
    intro j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    by_cases h : j=i
    · subst j; cases e : a i <;> simp [flip,Function.update,e]
    · simp [flip,h]
  rw [hammingDist,E,card_singleton]

theorem exists_flip_of_hamming_one {k : ℕ} {a b : Fin k → Bool}
    (h : hammingDist a b=1) : ∃ i, b = flip a i := by
  rw [hammingDist,card_eq_one] at h
  obtain ⟨i,hi⟩ := h
  refine ⟨i,funext fun j => ?_⟩
  have e : (a j ≠ b j) ↔ j=i := by
    simpa using (show j ∈ (univ.filter fun u => a u ≠ b u) ↔ j ∈ ({i}:Finset (Fin k)) by rw [hi])
  by_cases h : j=i
  · have ne := e.mpr h
    subst j
    cases ea : a i <;> cases eb : b i <;> simp [flip,ea,eb] at ne ⊢
  · have hb : a j=b j := not_ne_iff.mp (fun hh => h (e.mp hh))
    simpa [flip,Function.update_of_ne h] using hb.symm

def graph (k m : ℕ) : SimpleGraph (Vertex k m) where
  Adj a b := (a.1=b.1 ∧ a.2≠b.2) ∨ hammingDist a.1 b.1=1
  symm := ⟨by
    intro a b h
    rcases h with ⟨e,ne⟩|hu
    · exact Or.inl ⟨e.symm,ne.symm⟩
    · exact Or.inr (by rwa [hammingDist_comm])⟩
  loopless := ⟨fun a => by simp [hammingDist_self]⟩

instance (k m : ℕ) : DecidableRel (graph k m).Adj :=
  fun a b => inferInstanceAs (Decidable ((a.1=b.1 ∧ a.2≠b.2) ∨ hammingDist a.1 b.1=1))

theorem flip_injective {k : ℕ} (a : Fin k → Bool) : Function.Injective (flip a) := by
  intro i j e
  by_contra ne
  have hh := congrFun e i
  cases h : a i <;> simp [flip,Function.update_of_ne ne,h] at hh

/-- The parameterized family has degree `(k+1)m-1` at each vertex. -/
theorem regular {k m : ℕ} (hm : 0 < m) : (graph k m).IsRegularOfDegree ((k+1)*m-1) := by
  classical
  intro p
  let A := (univ.erase p.2).image (fun j => (p.1,j))
  let B := (univ : Finset (Fin k×Fin m)).image (fun q => (flip p.1 q.1,q.2))
  have Ainj : Function.Injective (fun j : Fin m => (p.1,j)) :=
    fun _ _ e => congrArg Prod.snd e
  have Binj : Function.Injective (fun q : Fin k×Fin m => (flip p.1 q.1,q.2)) :=
    fun _ _ e => Prod.ext (flip_injective _ (congrArg (fun p : Vertex k m => p.1) e)) (congrArg (fun p : Vertex k m => p.2) e)
  have he : (graph k m).neighborFinset p = A ∪ B := by
    apply Finset.ext
    intro q
    simp only [mem_neighborFinset,mem_union]
    constructor
    · intro h
      rcases h with ⟨e,ne⟩|hh
      · exact Or.inl (mem_image.mpr ⟨q.2,by simp [Ne.symm ne],Prod.ext e rfl⟩)
      · obtain ⟨i,hi⟩ := exists_flip_of_hamming_one hh
        exact Or.inr (mem_image.mpr ⟨(i,q.2),mem_univ _,Prod.ext hi.symm rfl⟩)
    · intro h
      rcases h with h|h
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact Or.inl ⟨rfl,(ne_of_mem_erase hj).symm⟩
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact Or.inr (hamming_flip _ _)
  have dAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro q ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    have e1 : flip p.1 j.1 = p.1 := congrArg (fun x : Vertex k m => x.1) e
    have hf := hamming_flip p.1 j.1
    rw [e1,hammingDist_self] at hf
    omega
  rw [degree,he,card_union_of_disjoint dAB]
  have aa : A.card=m-1 := by
    dsimp [A]; rw [card_image_of_injective _ Ainj]
    simp
  have bb : B.card=k*m := by
    dsimp [B]; rw [card_image_of_injective _ Binj]
    simp
  rw [aa,bb,Nat.add_mul]
  omega

#print axioms regular


private lemma flip_moves_towards {k : ℕ} (a b : Fin k → Bool) (i : Fin k)
    (hi : a i ≠ b i) : hammingDist (flip a i) b + 1 = hammingDist a b := by
  let S := (univ : Finset (Fin k)).filter (fun j => a j ≠ b j)
  have he : (univ.filter fun j => flip a i j ≠ b j) = S.erase i := by
    apply Finset.ext
    intro j
    simp only [mem_filter,mem_univ,true_and,mem_erase,S]
    by_cases e : j=i
    · subst j
      cases ha : a i <;> cases hb : b i <;> simp [flip,Function.update,ha,hb] at hi ⊢
    · simp [flip,e]
  have hs : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
  have hc : 0 < S.card := card_pos.mpr ⟨i,hs⟩
  change (univ.filter fun j => flip a i j ≠ b j).card + 1 = S.card
  rw [he,card_erase_of_mem hs]
  omega

private lemma walk_same_fibre_id {k m : ℕ} (p q : Vertex k m) (h : p.2=q.2) :
    ∃ w : (graph k m).Walk p q, w.length ≤ hammingDist p.1 q.1 := by
  by_cases hb : p.1=q.1
  · have e : p=q := Prod.ext hb h
    subst q
    exact ⟨.nil,Nat.zero_le _⟩
  · have ex : ∃ i, p.1 i ≠ q.1 i := by
      by_contra! no
      exact hb (funext no)
    obtain ⟨i,hi⟩ := ex
    let r : Vertex k m := (flip p.1 i,q.2)
    have adj : (graph k m).Adj p r := Or.inr (hamming_flip _ _)
    have hh : hammingDist r.1 q.1+1=hammingDist p.1 q.1 := flip_moves_towards _ _ _ hi
    have lt : hammingDist r.1 q.1<hammingDist p.1 q.1 := by omega
    obtain ⟨w,hw⟩ := walk_same_fibre_id r q rfl
    exact ⟨.cons adj w,by simp; omega⟩
termination_by hammingDist p.1 q.1

private lemma short_walk {k m : ℕ} (p q : Vertex k m) :
    ∃ w : (graph k m).Walk p q, w.length ≤ max 1 (hammingDist p.1 q.1) := by
  by_cases hs : p.2=q.2
  · obtain ⟨w,hw⟩ := walk_same_fibre_id p q hs
    exact ⟨w,hw.trans (le_max_right _ _)⟩
  by_cases hb : p.1=q.1
  · exact ⟨.cons (Or.inl ⟨hb,hs⟩) .nil, by exact le_max_left _ _⟩
  · have ex : ∃ i, p.1 i ≠ q.1 i := by
      by_contra! no
      exact hb (funext no)
    obtain ⟨i,hi⟩ := ex
    let r : Vertex k m := (flip p.1 i,q.2)
    have adj : (graph k m).Adj p r := Or.inr (hamming_flip _ _)
    have hh : hammingDist r.1 q.1+1=hammingDist p.1 q.1 := flip_moves_towards _ _ _ hi
    obtain ⟨w,hw⟩ := walk_same_fibre_id r q rfl
    refine ⟨.cons adj w,?_⟩
    have hl := le_max_right 1 (hammingDist p.1 q.1)
    simp
    omega

private lemma walk_lower {k m : ℕ} {p q : Vertex k m} (w : (graph k m).Walk p q) :
    hammingDist p.1 q.1 ≤ w.length := by
  induction w with
  | nil => simp
  | @cons p r q h w ih =>
    have u : hammingDist p.1 r.1 ≤ 1 := by
      rcases h with ⟨h,_⟩|h
      · simp [h]
      · simp [h]
    have := hammingDist_triangle p.1 r.1 q.1
    simp
    omega

/-- Distances between distinct clique fibers are their cube distances, and
within one clique they are at most one. -/
theorem connected_family {k m : ℕ} (hm : 0<m) : (graph k m).Connected := by
  let u : Fin m := ⟨0,hm⟩
  have : Nonempty (Vertex k m) := ⟨(fun _ => false,u)⟩
  constructor
  intro p q
  exact ⟨(short_walk p q).choose⟩

theorem diameter_family {k m : ℕ} (hk : 0<k) (hm : 0<m) : (graph k m).diam=k := by
  let _ : Nonempty (Vertex k m) := ⟨(fun _ => false,⟨0,hm⟩)⟩
  obtain ⟨p,q,h⟩ := (graph k m).exists_dist_eq_diam
  obtain ⟨w,hw⟩ := short_walk p q
  have hu : max 1 (hammingDist p.1 q.1) ≤ k := max_le (by omega)
    (by simpa using hammingDist_le_card_fintype (x:=p.1) (y:=q.1))
  have up : (graph k m).diam ≤ k := h ▸ ((graph k m).dist_le w).trans (hw.trans hu)
  let a : Vertex k m := (fun _ => false,⟨0,hm⟩)
  let b : Vertex k m := (fun _ => true,⟨0,hm⟩)
  obtain ⟨z,hz⟩ := (connected_family (k:=k) hm).exists_walk_length_eq_dist a b
  have hd : hammingDist a.1 b.1=k := by simp [a,b,hammingDist]
  have lo := walk_lower z
  rw [hd,hz] at lo
  exact Nat.le_antisymm up (lo.trans ((graph k m).dist_le_diam
    ((graph k m).connected_iff_ediam_ne_top.mp (connected_family hm))))

#print axioms diameter_family

/-- A neighbor either lies in the central clique or in a single-flip fiber. -/
theorem adj_iff_fibers {k m : ℕ} (p q : Vertex k m) :
    (graph k m).Adj p q ↔
      (p.1 = q.1 ∧ p.2 ≠ q.2) ∨ ∃ i, q.1 = flip p.1 i := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (exists_flip_of_hamming_one h)
  · intro h
    rcases h with h | ⟨i,hi⟩
    · exact Or.inl h
    · exact Or.inr (hi ▸ hamming_flip p.1 i)

/-- Changing different cube coordinates produces nonadjacent outer fibers. -/
private lemma hamming_flips {k : ℕ} (a : Fin k → Bool) {i j : Fin k} (h : i ≠ j) :
    hammingDist (flip a i) (flip a j) = 2 := by
  have e : (univ.filter fun l => flip a i l ≠ flip a j l) = {i,j} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    by_cases hi : l = i
    · subst l
      cases ha : a i <;> simp [flip, Function.update_of_ne h, ha]
    · by_cases hj : l = j
      · subst l
        cases ha : a j <;> simp [flip, ha, h.symm]
      · simp [flip, hi, hj]
  rw [hammingDist,e]
  simp [h]

theorem outer_adj_iff {k m : ℕ} (a : Fin k → Bool) (i j : Fin k) (s t : Fin m) :
    (graph k m).Adj (flip a i,s) (flip a j,t) ↔ i = j ∧ s ≠ t := by
  by_cases h : i = j
  · subst j
    change ((_ = _ ∧ s ≠ t) ∨ hammingDist (flip a i) (flip a i) = 1) ↔ i=i ∧ s ≠ t
    simp
  · change ((flip a i = flip a j ∧ s ≠ t) ∨ hammingDist (flip a i) (flip a j) = 1) ↔
        i = j ∧ s ≠ t
    rw [hamming_flips a h]
    have ne : flip a i ≠ flip a j := fun e => h (flip_injective a e)
    simp [h,ne]

theorem central_outer_adj {k m : ℕ} (a : Fin k → Bool) (i : Fin k) (s t : Fin m) :
    (graph k m).Adj (a,s) (flip a i,t) := Or.inr (hamming_flip _ _)

#print axioms outer_adj_iff

private theorem flip_undo {k : ℕ} (a : Fin k → Bool) (i : Fin k) :
    flip (flip a i) i = a := by
  funext j
  by_cases h : j=i
  · subst j; simp [flip]
  · simp [flip,h]

theorem flip_increases_distance {k : ℕ} (a b : Fin k → Bool) (i : Fin k)
    (hi : a i = b i) :
    hammingDist (flip a i) b = hammingDist a b + 1 := by
  have ne : flip a i i ≠ b i := by
    cases e : a i <;> simp [flip,e,← hi]
  have h := flip_moves_towards (flip a i) b i ne
  rw [flip_undo] at h
  exact h.symm

/-- At distance two, an outer clique reaches the target exactly when
its index is one of the two differing cube coordinates. -/
theorem outer_adj_distance_two {k m : ℕ} (a : Fin k → Bool) (q : Vertex k m)
    (i : Fin k) (s : Fin m) (h : hammingDist a q.1 = 2) :
    (graph k m).Adj (flip a i,s) q ↔ a i ≠ q.1 i := by
  change ((flip a i = q.1 ∧ s ≠ q.2) ∨ hammingDist (flip a i) q.1 = 1) ↔ _
  by_cases hι : a i = q.1 i
  · have hh := flip_increases_distance a q.1 i hι
    rw [h] at hh
    have ne : flip a i ≠ q.1 := by
      intro c
      rw [c,hammingDist_self] at hh
      omega
    simp [hι,ne,hh]
  · have hh := flip_moves_towards a q.1 i hι
    rw [h] at hh
    have hh' : hammingDist (flip a i) q.1 = 1 := by omega
    simp [hι,hh']

theorem outer_not_adj_far {k m : ℕ} (a : Fin k → Bool) (q : Vertex k m)
    (i : Fin k) (s : Fin m) (h : 2 < hammingDist a q.1) :
    ¬ (graph k m).Adj (flip a i,s) q := by
  intro adj
  have h₀ : hammingDist (flip a i) q.1 ≤ 1 := by
    rcases adj with ⟨adj,_⟩ | adj
    · change flip a i = q.1 at adj
      simp [adj]
    · exact adj.le
  have hh := hammingDist_triangle a (flip a i) q.1
  rw [hamming_flip] at hh
  omega

#print axioms outer_adj_distance_two
#print axioms outer_not_adj_far

/-- Record which cube coordinates differ from the center. -/
def differences {k : ℕ} (a b : Fin k → Bool) : Finset (Fin k) :=
  univ.filter fun i => a i ≠ b i

def flipSet {k : ℕ} (a : Fin k → Bool) (S : Finset (Fin k)) : Fin k → Bool :=
  fun i => if i ∈ S then !a i else a i

theorem differences_flipSet {k : ℕ} (a : Fin k → Bool) (S : Finset (Fin k)) :
    differences a (flipSet a S) = S := by
  ext i
  simp only [differences, flipSet]
  by_cases h : i ∈ S
  · cases a i <;> simp [h]
  · simp [h]

theorem flipSet_differences {k : ℕ} (a b : Fin k → Bool) :
    flipSet a (differences a b) = b := by
  funext i
  by_cases h : a i = b i
  · simp [flipSet,differences,h]
  · have eq : (!a i) = b i := by
      cases ha : a i <;> cases hb : b i <;> simp_all
    simp [flipSet,differences,h,eq]

/-- Every second-sphere base vertex corresponds to exactly one two-element
set of coordinates. This is a bijection for all dimensions. -/
def secondSphereEquiv {k : ℕ} (a : Fin k → Bool) :
    {b : Fin k → Bool // hammingDist a b = 2} ≃ {S : Finset (Fin k) // S.card = 2} where
  toFun b := ⟨differences a b.1,b.2⟩
  invFun S := ⟨flipSet a S.1,by
    change (differences a (flipSet a S.1)).card = 2
    rw [differences_flipSet]
    exact S.2⟩
  left_inv b := Subtype.ext (flipSet_differences a b.1)
  right_inv S := Subtype.ext (differences_flipSet a S.1)

#print axioms secondSphereEquiv

/-- For a distance-two target the complete list of common neighbors is the
union of the outer fibers indexed by differing coordinates. -/
theorem common_distance_two {k m : ℕ} (p q y : Vertex k m)
    (h : hammingDist p.1 q.1 = 2) :
    ((graph k m).Adj p y ∧ (graph k m).Adj y q) ↔
      ∃ i ∈ differences p.1 q.1, y.1 = flip p.1 i := by
  constructor
  · intro ⟨hy,hq⟩
    rw [adj_iff_fibers] at hy
    rcases hy with ⟨e,_⟩ | ⟨i,e⟩
    · rcases hq with ⟨hq,_⟩ | hq
      · change y.1 = q.1 at hq
        rw [e,hq,hammingDist_self] at h
        omega
      · change hammingDist y.1 q.1 = 1 at hq
        rw [e,hq] at h
        omega
    · have hq' : (graph k m).Adj (flip p.1 i,y.2) q := by
        rwa [← e, Prod.eta]
      refine ⟨i, ?_, e⟩
      simpa [differences] using (outer_adj_distance_two p.1 q i y.2 h).mp hq'
  · rintro ⟨i,hi,he⟩
    have H := (outer_adj_distance_two p.1 q i y.2 h).mpr (by simpa [differences] using hi)
    refine ⟨(adj_iff_fibers p y).mpr (Or.inr ⟨i,he⟩), ?_⟩
    rwa [← he, Prod.eta] at H

/-- At larger distances there are no two-hop contributions. -/
theorem no_common_far {k m : ℕ} (p q y : Vertex k m)
    (h : 2 < hammingDist p.1 q.1) :
    ¬ ((graph k m).Adj p y ∧ (graph k m).Adj y q) := by
  rintro ⟨h₁,h₂⟩
  let w : (graph k m).Walk p q := .cons h₁ (.cons h₂ .nil)
  have := walk_lower w
  have hw : w.length = 2 := rfl
  omega

#print axioms common_distance_two
#print axioms no_common_far

theorem common_central {k m : ℕ} (a : Fin k → Bool) (x z : Fin m) (y : Vertex k m) :
    ((graph k m).Adj (a,x) y ∧ (graph k m).Adj y (a,z)) ↔
      (graph k m).Adj (a,x) y ∧ y ≠ (a,z) := by
  constructor
  · intro ⟨h,h'⟩
    exact ⟨h,h'.ne⟩
  · intro ⟨h,ne⟩
    refine ⟨h,?_⟩
    rcases (adj_iff_fibers (a,x) y).mp h with ⟨e,_⟩ | ⟨i,e⟩
    · exact Or.inl ⟨e.symm,fun eq => ne (Prod.ext e.symm eq)⟩
    · have h' := (central_outer_adj a i z y.2).symm
      rwa [← e, Prod.eta] at h'

theorem common_outer {k m : ℕ} (a : Fin k → Bool) (i : Fin k) (s t : Fin m)
    (y : Vertex k m) :
    ((graph k m).Adj (a,s) y ∧ (graph k m).Adj y (flip a i,t)) ↔
      (y.1 = a ∧ y.2 ≠ s) ∨ (y.1 = flip a i ∧ y.2 ≠ t) := by
  constructor
  · intro ⟨h,h'⟩
    rcases (adj_iff_fibers (a,s) y).mp h with ⟨e,ne⟩ | ⟨j,e⟩
    · exact Or.inl ⟨e.symm,ne.symm⟩
    · have h'' : (graph k m).Adj (flip a j,y.2) (flip a i,t) := by
        rwa [← e,Prod.eta]
      obtain ⟨rfl,ne⟩ := (outer_adj_iff a j i y.2 t).mp h''
      exact Or.inr ⟨e,ne⟩
  · intro h
    rcases h with ⟨e,ne⟩ | ⟨e,ne⟩
    · refine ⟨Or.inl ⟨e.symm,ne.symm⟩,?_⟩
      have hh := central_outer_adj a i y.2 t
      rwa [show (a,y.2) = y from Prod.ext e.symm rfl] at hh
    · refine ⟨(adj_iff_fibers (a,s) y).mpr (Or.inr ⟨i,e⟩),?_⟩
      exact Or.inl ⟨e,ne⟩

#print axioms common_central
#print axioms common_outer

end KiwiLean.Wave2_5CubeGraph
