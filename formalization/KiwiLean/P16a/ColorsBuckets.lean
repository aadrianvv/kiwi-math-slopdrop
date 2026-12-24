module

public import KiwiLean.P16a.ColorsThinning

/-! A deterministic substitute for sampling the later positions of prime
supports. Partition each pool into buckets and use the tuple of bucket
indices as a color. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

variable {ι V J : Type} [DecidableEq ι] [DecidableEq V] [DecidableEq J] [Fintype J]

/-- Every pool of at most `k*L` symbols splits into `k` buckets of size at most `L`. -/
theorem buckets (S : Finset V) {k L : ℕ} (hk : 0 < k) (h : S.card ≤ k * L) :
    ∃ b : V → Fin k, ∀ i, (S.filter fun x => b x = i).card ≤ L := by
  obtain ⟨e⟩ : Nonempty (S ↪ Fin k × Fin L) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let b (x : V) := if hx : x ∈ S then (e ⟨x,hx⟩).1 else ⟨0,hk⟩
  let g (x : V) := if hx : x ∈ S then (e ⟨x,hx⟩).2.val else 0
  refine ⟨b,fun i => ?_⟩
  rw [← card_range L]
  apply card_le_card_of_injOn g
  · intro x hx
    have hs := (mem_filter.mp hx).1
    exact mem_range.mpr (by simp [g,hs])
  · intro x hx y hy he
    obtain ⟨hx,hxi⟩ := mem_filter.mp hx
    obtain ⟨hy,hyi⟩ := mem_filter.mp hy
    have hb := hxi.trans hyi.symm
    simp only [b,g,dite_eq_left hx,dite_eq_left hy] at hb he
    exact congrArg Subtype.val (e.injective (Prod.ext hb (Fin.ext he)))

/-- Finite thinning with a pool in each later position. One can take
`K j = ⌈|S j| / L⌉` for nonempty pools. Only two bucket tuples are used. -/
theorem thin_buckets (E : Finset ι) (x y : ι → V) (P : ι → Finset V)
    (R : Finset V) (S : J → Finset V) (p : ι → J → V) (K : J → ℕ)
    {v w s L : ℕ} (hv : 0 < v) (hk : ∀ j, 0 < K j)
    (hx : (E.image x).card ≤ v) (hy : (E.image y).card ≤ w)
    (hn : 4*v ≤ E.card) (hS : ∀ j, (S j).card ≤ K j * L)
    (hp : ∀ i ∈ E, ∀ j, p i j ∈ S j)
    (hs : ∀ i ∈ E, P i ⊆ {x i,y i} ∪ R ∪ univ.image (p i))
    (hw : 4*(w:ℝ) ≤ colorBound E.card v (∏ j, K j))
    (hr : 8*((s + R.card + 2*(Fintype.card J * L) : ℕ):ℝ) ≤
      colorBound E.card v (∏ j, K j)) :
    ∃ A ⊆ E, (A.biUnion P).card + s ≤ A.card ∧
      (A.card : ℝ) ≤ 96 * ((s + R.card + 2*(Fintype.card J * L) : ℕ):ℝ) *
        Real.log (2*w) := by
  choose b hb using fun j => buckets (S j) (hk j) (hS j)
  let c (i : ι) (j : J) := b j (p i j)
  let tail (z : ∀ j, Fin (K j)) := univ.biUnion fun j => (S j).filter fun a => b j a = z j
  have hc : (E.image c).card ≤ ∏ j, K j := by
    simpa [Fintype.card_pi] using card_le_univ (E.image c)
  refine thin_supports E x y c P R tail hv (prod_pos fun j _ => hk j)
    hx hy hc hn ?_ ?_ hw hr
  · intro i hi
    refine (hs i hi).trans (union_subset_union Subset.rfl ?_)
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hp i hi j,rfl⟩⟩
  · intro z _
    rw [← card_univ]
    exact card_biUnion_le_card_mul _ _ L fun j _ => hb j (z j)

end KiwiLean.P16a
