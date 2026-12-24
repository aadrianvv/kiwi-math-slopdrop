import KiwiLean.R552.WrongTilt
import KiwiLean.R552.PairFamilies
import KiwiLean.R552.MinimumEdits

/-!
# Wrong incidences and opposite sides of the actual block graph

The natural side labels are fixed by the block coordinates. A load
counts wrong incidences at a vertex. Regularity makes its value also
the number of missing neighbors on the opposite side.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.High
open Rounding

abbrev Colour (q : ℕ) := Fin q × Bool
abbrev Vert (q d : ℕ) := BlockVertices q d

variable {q d : ℕ} {a b : Vert q d}

def bar (c : Colour q) : Colour q := (c.1,!c.2)
def side (v : Vert q d) : Colour q := ((slots q d).symm v).1
def part (d : ℕ) (c : Colour q) : Finset (Vert q d) :=
  univ.filter fun v => side v = c
def component (v : Vert q d) := part d (side v) ∪ part d (bar (side v))

@[simp] lemma bar_bar (c : Colour q) : bar (bar c) = c := by simp [bar]

lemma bar_ne (c : Colour q) : bar c ≠ c := by
  rintro h
  have hh : (!c.2) = c.2 := congrArg Prod.snd h
  cases c.2 <;> simp_all

lemma bar_flip {c e : Colour q} : bar c = e ↔ bar e = c :=
  ⟨fun h => h ▸ bar_bar c,fun h => h ▸ bar_bar e⟩

lemma block_adj : (blockGraph q d).Adj a b ↔ bar (side a) = side b := by
  rcases a with ⟨i,u|u⟩ <;> rcases b with ⟨j,v|v⟩ <;>
    simp [blockGraph,sameIndex,completeBipartiteGraph_adj,side,bar,slots]

@[simp] lemma mem_part {c : Colour q} : a ∈ part d c ↔ side a = c := by simp [part]

@[simp] lemma size_part (d : ℕ) (c : Colour q) : (part d c).card = d := by
  let f (i : Fin d) := slots q d (c,i)
  have he : part d c = univ.image f := by
    ext v
    rw [mem_part,mem_image]
    obtain ⟨⟨a,i⟩,rfl⟩ := (slots q d).surjective v
    simp [side,f,eq_comm]
  have hi : Function.Injective f :=
    fun _ _ h => (Prod.mk.inj ((slots q d).injective h)).2
  rw [he,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

lemma component_size (v : Vert q d) : (component v).card ≤ 2*d := by
  exact (card_union_le _ _).trans (by rw [size_part,size_part,two_mul])

def incompatible (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]
    (L : Vert q d → Colour q) (a : Vert q d) :=
  (G.neighborFinset a).filter fun b => bar (L a) ≠ L b

variable (G : SimpleGraph (Vert q d)) [DecidableRel G.Adj]

@[simp] lemma mem_incompatible {L : Vert q d → Colour q} :
    b ∈ incompatible G L a ↔ G.Adj a b ∧ bar (L a) ≠ L b := by
  simp [incompatible]

lemma wrong_side : b ∈ incompatible G side a ↔ s(a,b) ∈ wrong G := by
  rw [mem_incompatible,wrong,Sparse.mem_additions]
  exact and_congr Iff.rfl (not_congr block_adj.symm)

def load (a : Vert q d) : ℝ := ((incompatible G side a).card:ℝ)

lemma load_nonneg (a : Vert q d) : 0 ≤ load G a := Nat.cast_nonneg _

lemma load_le (hr : G.IsRegularOfDegree d) (a : Vert q d) : load G a ≤ d :=
  Nat.cast_le.mpr ((card_le_card (filter_subset _ _)).trans_eq
    ((G.card_neighborFinset_eq_degree a).trans (hr.degree_eq a)))

lemma load_sum : (∑ a, load G a) = 2 * (wrong G).card := by
  classical
  let H := G \ blockGraph q d
  have hn (a : Vert q d) : incompatible G side a = H.neighborFinset a := by
    ext b
    rw [mem_incompatible,H.mem_neighborFinset,SimpleGraph.sdiff_adj,block_adj]
  have he : H.edgeFinset = wrong G := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [← wrong_side,hn,H.mem_neighborFinset]
      simp
  simp only [load,hn,H.card_neighborFinset_eq_degree,← Nat.cast_sum,
    H.sum_degrees_eq_twice_card_edges,Nat.cast_mul,Nat.cast_ofNat]
  rw [← he]
  congr 4
  exact Subsingleton.elim _ _

lemma missing_load (hr : G.IsRegularOfDegree d) (a : Vert q d) :
    ((part d (bar (side a)) \ G.neighborFinset a).card:ℝ) = load G a := by
  have h : incompatible G side a = G.neighborFinset a \ part d (bar (side a)) := by
    ext b
    simp [eq_comm]
  rw [load,h,card_sdiff,card_sdiff,inter_comm,G.card_neighborFinset_eq_degree,
    hr.degree_eq,size_part]

#print axioms load_sum
#print axioms missing_load
end KiwiLean.R552.High
