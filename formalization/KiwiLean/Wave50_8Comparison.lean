module
public import KiwiLean.Wave50_8LongBranch
public import KiwiLean.Wave50_8Nontrivial
public import KiwiLean.Wave50_8Fibres
public import KiwiLean.Wave50_8BreakSwaps
public import KiwiLean.Wave50_8DivisorLimit
public import Mathlib.Data.Nat.Sqrt

/-! Uniform dilution of a sampled exact descent class by block inflation. -/
@[expose] public section
namespace KiwiLean.Wave50_8
open Equiv Function Wave50_8Decode
open Wave50_8DivisorLimit (scaledCuts nontrivialCuts mem_scaledCuts_iff)

private def projectedOrder (b : Bool) (d : ℕ) (w : List ℕ) :=
  if b then firstOrder (w.map (· / d)) else lastOrder (w.map (· / d))

private def legalWords (n : ℕ) (I : Finset ℕ) :=
  {w : List ℕ // w.Perm (List.range n) ∧ w.Pairwise (respects (· ∈ I))}

private theorem beta_le_of_lifts {k m n d : ℕ} {I J : Finset ℕ}
    (h : ∀ p : Perm (Fin m), HasCuts (· ∈ J) p →
      ∃ f : Fin k → List ℕ, Injective f ∧ ∀ i,
        (f i).Perm (List.range n) ∧ (f i).Pairwise (respects (· ∈ I)) ∧
        ∃ b : Bool, projectedOrder b d (f i) = inverseWord p) :
    k * beta m J ≤ 2 * beta n I := by
  classical
  let A := {p : Perm (Fin m) // HasCuts (· ∈ J) p}
  let e := inverseWordsEquiv n (· ∈ I)
  let _ : Finite (legalWords n I) := Finite.of_equiv _ e
  have hc := Nat.card_congr e
  change k * Nat.card A ≤ 2 * Nat.card _
  rw [hc]
  apply two_decoder_bound (β := legalWords n I) k (fun a : A => inverseWord a.val)
      (fun _ _ he => Subtype.ext (inverseWord_injective he))
      (fun b w => projectedOrder b d w.val)
  intro a
  obtain ⟨f,hf,hg⟩ := h a.val a.property
  refine ⟨fun i => ⟨f i,(hg i).1,(hg i).2.1⟩, ?_, fun i => (hg i).2.2⟩
  exact fun _ _ he => hf (congrArg Subtype.val he)

private theorem respects_swap {I : Finset ℕ} (x y : ℕ) (hn : ¬ RunAdjacent x y) :
    respects (· ∈ I) y x :=
  ⟨fun h => (hn (Or.inl h)).elim, fun h => (hn (Or.inr h)).elim⟩

private theorem many_break_lifts {k d : ℕ} {I : Finset ℕ} {word labels : List ℕ}
    (hd : 2 ≤ d) (hn : word.Nodup) (hl : labels.Nodup)
    (hmap : word.map (· / d) = blockWord d labels)
    (hw : word.Pairwise (respects (· ∈ I))) (hk : k ≤ breakCount word + 1) :
    ∃ f : Fin k → List ℕ, Injective f ∧ ∀ i, (f i).Perm word ∧
      (f i).Pairwise (respects (· ∈ I)) ∧ ∃ b : Bool, projectedOrder b d (f i) = labels := by
  let idx (i : Fin k) : Fin (breakVariants word).length :=
    ⟨i, by rw [length_breakVariants]; exact i.isLt.trans_le hk⟩
  refine ⟨fun i => (breakVariants word).get (idx i), ?_, ?_⟩
  · intro i j he
    exact Fin.ext (congrArg (fun x : Fin (breakVariants word).length => x.val)
      ((nodup_breakVariants hn).get_inj_iff.mp he))
  · intro i
    have hm := (breakVariants word).get_mem (idx i)
    have hp := breakVariants_sound (respects_swap (I := I)) hw hm
    exact ⟨hp.1, hp.2, true, breakVariants_firstOrder _ hd hl hmap hm⟩

private theorem variants_of_inflation {k d : ℕ} {I : Finset ℕ} {word labels : List ℕ}
    (hd : 2 ≤ d) (hn : word.Nodup) (hl : labels.Nodup)
    (hmap : word.map (· / d) = blockWord d labels)
    (hw : word.Pairwise (respects (· ∈ I))) (hb : 0 < breakCount word)
    (hsq : k*k ≤ word.length) :
    ∃ f : Fin k → List ℕ, Injective f ∧ ∀ i, (f i).Perm word ∧
      (f i).Pairwise (respects (· ∈ I)) ∧ ∃ b : Bool, projectedOrder b d (f i) = labels := by
  by_cases h : k ≤ breakCount word + 1
  · exact many_break_lifts hd hn hl hmap hw h
  have legal (x y : ℕ) (hxy : ¬ RunAdjacent x y) : respects (· ∈ I) x y :=
    respects_swap y x (fun hyx => hxy (hyx.elim Or.inr Or.inl))
  obtain ⟨L,_,hlen,f,hf,hg⟩ := exists_long_run_variants legal _ hd hl hmap hn hw hb
  have hk : k ≤ L := by
    by_contra! hsmall
    have bound := Nat.mul_lt_mul_of_pos_left hsmall (k := k) (by omega)
    exact (not_lt_of_ge (hsq.trans hlen)) ((Nat.mul_le_mul_right L (by omega : breakCount word+1 ≤ k)).trans_lt bound)
  refine ⟨fun i => f (Fin.castLE hk i), hf.comp (fun _ _ he => Fin.ext (congrArg (fun x : Fin L => x.val) he)), ?_⟩
  intro i
  obtain ⟨hp,hr,hdc⟩ := hg (Fin.castLE hk i)
  exact ⟨hp,hr,hdc.elim (fun he => ⟨true,he⟩) (fun he => ⟨false,he⟩)⟩

/-- Sampling the cuts at multiples of d loses a factor of at least floor(sqrt n)/2,
uniformly over all nontrivial exact descent classes. -/
theorem sampled_descent_comparison {m d : ℕ} (hd : 2 ≤ d) {I : Finset ℕ}
    (hI : I ∈ nontrivialCuts (m*d)) :
    (m*d).sqrt * beta m (scaledCuts d I) ≤ 2 * beta (m*d) I := by
  obtain ⟨q, hq⟩ := exists_block_inflation (m := m) (d := d) (· ∈ I)
  apply beta_le_of_lifts (d := d)
  intro p hp
  have hcut : HasCuts (· ∈ I) (inflate p q) :=
    hq p (fun i j he => (hp i j he).trans (mem_scaledCuts_iff (by omega)))
  let w := inverseWord (inflate p q)
  have hw : w.Pairwise (respects (· ∈ I)) := (pairwise_inverseWord _ _).mpr hcut
  have hlen : w.length = m*d := List.length_ofFn
  obtain ⟨f,hf,hg⟩ := variants_of_inflation hd (inverseWord_nodup (inflate p q))
    (inverseWord_nodup p) (map_inverseWord_inflate p q) hw (inverseWord_breakCount_pos hI hcut)
    (by rw [hlen]; exact Nat.sqrt_le (m*d))
  exact ⟨f,hf,fun i => ⟨(hg i).1.trans (inverseWord_perm _),(hg i).2⟩⟩

#print axioms sampled_descent_comparison
end KiwiLean.Wave50_8
