import KiwiLean.R418.OrbitCompactness
import KiwiLean.R418.ExteriorRamsey

/-! Lift a genuinely ordered sequence to a countable-order indiscernible
one in the *original* oligomorphic permutation domain. Finite arities
are thinned simultaneously by R052 and orbit-restrictStage König compactness
handles the dense order type without relying on an external EM theorem. -/
namespace KiwiLean.R418
open Finset
variable {α β ι : Type*} [Fintype β] {G : Subgroup (Equiv.Perm α)}

private theorem named_homogeneous_rows [Infinite α] (G : Subgroup (Equiv.Perm α)) (b : β → α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (W : ℕ → α) (m : ℕ) :
    ∃ H : Finset ℕ, H.card=m ∧ OrbitIndiscernibleOn G W (↑H : Set ℕ) (parameterEntries b) := by
  classical
  let O (n : ℕ) := NamedStage G b n
  let : ∀ n, Fintype (O n) := fun n => by
    let : Finite (O n) := finite_named_orbits G b (Fin n) oligo
    exact Fintype.ofFinite _
  let code (n : ℕ) (v : Fin n → α) : ℕ := ((Fintype.equivFin (O n)) (Quotient.mk _ v)).val
  let c (n : ℕ) (S : Finset ℕ) := if h : S.card=n then code n (W ∘ S.orderEmbOfFin h) else 0
  let K (n : ℕ) := Fintype.card (O n)
  let C := (range (m+1)).sup K
  obtain ⟨N,hN⟩ := KiwiLean.R052.uniform_ramsey ℕ C m m
  obtain ⟨U,_,hm,hom⟩ := hN (range N) (by simp) (fun S => c S.card S) (by
    intro S _ hs
    dsimp only [c]
    rw [dite_eq_left rfl]
    exact (Fin.isLt _).le.trans (Finset.le_sup (f:=K) (mem_range.mpr (by omega))))
  obtain ⟨H,hHU,hcard⟩ := Finset.exists_subset_card_eq hm
  refine ⟨H,hcard,?_⟩
  intro n p q hp hq
  have pH : indexBlock p ⊆ H := indexBlock_subset hp
  have qH : indexBlock q ⊆ H := indexBlock_subset hq
  have mn : n≤m := by simpa only [indexBlock_card,hcard] using card_le_card pH
  have col (f : Fin n ↪o ℕ) : c (indexBlock f).card (indexBlock f) = code n (W ∘ f) := by
    rw [indexBlock_card]
    dsimp only [c]
    rw [dite_eq_left (indexBlock_card f)]
    exact congrArg (fun t : Fin n ↪o ℕ => code n (W ∘ t)) (Finset.orderEmbOfFin_unique' _ (indexBlock_mem f)).symm
  have H := hom (indexBlock p) (pH.trans hHU) (indexBlock q) (qH.trans hHU)
    ((indexBlock_card p).trans (indexBlock_card q).symm) (by simpa only [indexBlock_card] using mn)
  change c (indexBlock p).card (indexBlock p)=c (indexBlock q).card (indexBlock q) at H
  rw [col,col] at H
  exact Quotient.exact ((Fintype.equivFin (O n)).injective (Fin.ext H))

/-- The order on the first `n` slots is *induced by the ultimate countable
index order*, not by natural-number restrictStage order. Thus an arbitrary order
type such as the rationals, and not only ω, is obtained. -/
private def OrderedStage [LinearOrder ι] (G : Subgroup (Equiv.Perm α)) (b : β → α)
    (enum : ℕ ≃ ι) (R : α → α → Prop) (n : ℕ) (v : Fin n → α) : Prop :=
  (∀ i j, R (v i) (v j) ↔ enum i.val < enum j.val) ∧
  ∀ k (p q : Fin k → Fin n), StrictMono (fun j => enum (p j).val) → StrictMono (fun j => enum (q j).val) →
    MatchOrbit G (parameterEntries b) (v ∘ p) (v ∘ q)

private theorem numbered {τ : Type*} [Fintype τ] (f : τ → ℕ) : ∃ (n : ℕ) (r : τ→Fin n), ∀ j, (r j).val=f j := by
  classical
  exact ⟨univ.sup f+1,fun j => ⟨f j,Nat.lt_succ_of_le (Finset.le_sup (mem_univ j))⟩,fun _=>rfl⟩

theorem ordered_orbit_indiscernibles [Infinite α] [LinearOrder ι] (enum : ℕ ≃ ι)
    (G : Subgroup (Equiv.Perm α)) (b : β → α) (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (R : α → α → Prop)
    (invariant : ∀ g ∈ G, (∀ a ∈ parameterEntries b, g a = a) → ∀ x y, R (g x) (g y) ↔ R x y)
    (W : ℕ → α) (sorted : ∀ i j, R (W i) (W j) ↔ i<j) :
    ∃ I : ι → α, (∀ i j, R (I i) (I j) ↔ i<j) ∧ OrbitIndiscernibleOn G I Set.univ (parameterEntries b) := by
  classical
  let P := OrderedStage G b enum R
  have inv (n) (v w : Fin n→α) (h : MatchOrbit G (parameterEntries b) v w) : P n v ↔ P n w := by
    have oneway (x y : Fin n→α) (hxy : MatchOrbit G (parameterEntries b) x y) (ok : P n x) : P n y := by
      obtain ⟨g,hg,hfix,hmove⟩ := hxy
      refine ⟨fun i j => ?_,fun k p q hp hq => ?_⟩
      · rw [←hmove i,←hmove j]; exact (invariant g hg hfix _ _).trans (ok.1 i j)
      · have restricted (r : Fin k→Fin n) : MatchOrbit G (parameterEntries b) (x ∘ r) (y ∘ r) :=
          ⟨g,hg,hfix,fun j=>hmove (r j)⟩
        exact (restricted p).symm.trans ((ok.2 k p q hp hq).trans (restricted q))
    exact ⟨oneway v w h,oneway w v h.symm⟩
  have restrictStage (i j) (h : i≤j) (v : Fin j→α) (ok : P j v) : P i (takePrefix h v) :=
    ⟨fun p q => ok.1 _ _,fun k p q hp hq => ok.2 k (fun a => (p a).castLE h) (fun a => (q a).castLE h) hp hq⟩
  have possible (n : ℕ) : ∃ v, P n v := by
    obtain ⟨H,hcard,hom⟩ := named_homogeneous_rows G b oligo W n
    let es : Fin n ↪ ι := ⟨fun i=>enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map es
    have sN : S.card=n := by simp [S]
    let ix (i : Fin n) : S := ⟨es i,mem_map_of_mem es (mem_univ _)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin sN).symm (ix i)
    let atPos (i : Fin n) := H.orderEmbOfFin hcard (rank i)
    have order (i j : Fin n) : atPos i < atPos j ↔ enum i.val < enum j.val :=
      (H.orderEmbOfFin hcard).lt_iff_lt.trans (S.orderIsoOfFin sN).symm.lt_iff_lt
    refine ⟨W ∘ atPos,fun i j => (sorted _ _).trans (order i j),?_⟩
    intro k p q hp hq
    let emb (r : Fin k→Fin n) (hr : StrictMono (fun j => enum (r j).val)) : Fin k ↪o ℕ :=
      OrderEmbedding.ofStrictMono (atPos ∘ r) (fun _ _ h => (order _ _).mpr (hr h))
    exact hom k (emb p hp) (emb q hq) (fun a=>H.orderEmbOfFin_mem hcard _) (fun a=>H.orderEmbOfFin_mem hcard _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness G b oligo P inv restrictStage possible
  let I := f ∘ enum.symm
  refine ⟨I,?_,?_⟩
  · intro i j
    obtain ⟨n,r,hr⟩ := numbered (fun s : Bool => enum.symm (cond s j i))
    have h := (ok n).1 (r false) (r true)
    simpa only [Function.comp_apply,hr,Bool.cond_false,Bool.cond_true,Equiv.apply_symm_apply,I] using h
  · intro k p q _ _
    obtain ⟨n,r,hr⟩ := numbered (Sum.elim (fun a : Fin k=>enum.symm (p a)) (fun a : Fin k=>enum.symm (q a)))
    let l (a : Fin k) := r (Sum.inl a)
    let u (a : Fin k) := r (Sum.inr a)
    have lo (a : Fin k) : (l a).val=enum.symm (p a) := hr _
    have hi (a : Fin k) : (u a).val=enum.symm (q a) := hr _
    have sl : StrictMono (fun a=>enum (l a).val) := by simpa only [lo,Equiv.apply_symm_apply] using p.strictMono
    have su : StrictMono (fun a=>enum (u a).val) := by simpa only [hi,Equiv.apply_symm_apply] using q.strictMono
    simpa only [Function.comp_def,lo,hi,I] using (ok n).2 k l u sl su

#print axioms ordered_orbit_indiscernibles
end KiwiLean.R418
