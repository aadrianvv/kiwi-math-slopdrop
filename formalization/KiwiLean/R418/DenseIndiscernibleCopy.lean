import KiwiLean.R418.OrbitCompactness
import Mathlib.Data.Rat.Denumerable
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Set.Infinite

/-! Stretch an already indiscernible row of arbitrary infinite index
order to the dense rationals while preserving *each* original finite
increasing orbit over the same finite named points, inside the original
group domain. No saturation or external EM extraction is needed. -/
namespace KiwiLean.R418
open Finset
variable {α κ : Type*} [Infinite α] [LinearOrder κ] [Infinite κ]

private theorem orderList (κ : Type*) [LinearOrder κ] [Infinite κ] (n : ℕ) : Nonempty (Fin n ↪o κ) := by
  obtain ⟨S,_,hs⟩ := (Set.infinite_univ : (Set.univ : Set κ).Infinite).exists_subset_card_eq n
  exact ⟨S.orderEmbOfFin hs⟩

/-- The order type of the source may have gaps, no density or completeness
assumption is needed. In particular any endless `Set` of indices can be
substituted through the induced order on its subtype. -/
theorem dense_copy_of_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ → α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ → α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  classical
  let enum := (nonempty_equiv_of_countable.some : ℕ ≃ ℚ)
  let b (i : D) : α := i.val
  have named : parameterEntries b=D := by
    ext x; constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp (show x∈univ.image b from hx); exact i.property
    · intro hx; exact mem_image_of_mem b (mem_univ (⟨x,hx⟩ : D))
  let P (n : ℕ) (v : Fin n→α) := ∀ k (p : Fin k→Fin n), StrictMono (fun j=>enum (p j).val) →
    ∀ s : Fin k ↪o κ, MatchOrbit G D (v ∘ p) (src ∘ s)
  have inv (n) (v w : Fin n→α) (h : MatchOrbit G (parameterEntries b) v w) : P n v ↔ P n w := by
    rw [named] at h
    have oneway (x y : Fin n→α) (hxy : MatchOrbit G D x y) (ok : P n x) : P n y := by
      intro k p hp s
      obtain ⟨g,hg,hfix,hmove⟩ := hxy
      have mv : MatchOrbit G D (x ∘ p) (y ∘ p) := ⟨g,hg,hfix,fun j=>hmove (p j)⟩
      exact mv.symm.trans (ok k p hp s)
    exact ⟨oneway v w h,oneway w v h.symm⟩
  have restrictStage (i j) (h : i≤j) (v : Fin j→α) (ok : P j v) : P i (takePrefix h v) :=
    fun k p hp s => ok k (fun a=>(p a).castLE h) hp s
  have possible (n : ℕ) : ∃ v, P n v := by
    let es : Fin n ↪ ℚ := ⟨fun i=>enum i.val,enum.injective.comp Fin.val_injective⟩
    let S := univ.map es
    have sN : S.card=n := by simp [S]
    let ix (i : Fin n) : S := ⟨es i,mem_map_of_mem es (mem_univ _)⟩
    let rank (i : Fin n) := (S.orderIsoOfFin sN).symm (ix i)
    let t := (orderList κ n).some
    let pos (i : Fin n) := t (rank i)
    have order (i j : Fin n) : pos i < pos j ↔ enum i.val < enum j.val :=
      t.lt_iff_lt.trans (S.orderIsoOfFin sN).symm.lt_iff_lt
    refine ⟨src ∘ pos,?_⟩
    intro k p hp s
    let emb : Fin k ↪o κ := OrderEmbedding.ofStrictMono (pos ∘ p) (fun _ _ h=>(order _ _).mpr (hp h))
    exact ind k emb s (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)
  obtain ⟨f,ok⟩ := oligomorphic_prefix_compactness G b oligo P inv restrictStage possible
  let J := f ∘ enum.symm
  have lift (k : ℕ) (p : Fin k ↪o ℚ) (s : Fin k ↪o κ) : MatchOrbit G D (J ∘ p) (src ∘ s) := by
    let a (j : Fin k) := enum.symm (p j)
    let n := univ.sup a+1
    let r (j : Fin k) : Fin n := ⟨a j,Nat.lt_succ_of_le (Finset.le_sup (mem_univ j))⟩
    have he (j : Fin k) : enum (r j).val=p j := enum.apply_symm_apply _
    have inc : StrictMono (fun j=>enum (r j).val) := by simpa only [he] using p.strictMono
    exact (ok n) k r inc s
  exact ⟨J,fun k p q _ _ => (lift k p (orderList κ k).some).trans (lift k q (orderList κ k).some).symm,lift⟩

private def ascendingPair {u v : ℚ} (h : u<v) : Fin 2 ↪o ℚ := by
  let f (i : Fin 2) := if i=0 then u else v
  have inc : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hj : j=0 := Subsingleton.elim _ _
    subst j
    simpa [f] using h
  exact OrderEmbedding.ofStrictMono f inc

/-- For an injective original row the dense copy is likewise injective. -/
theorem dense_copy_of_injective_orbit_indiscernible (G : Subgroup (Equiv.Perm α)) (D : Finset α)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (src : κ ↪ α)
    (ind : OrbitIndiscernibleOn G src Set.univ D) :
    ∃ J : ℚ ↪ α, OrbitIndiscernibleOn G J Set.univ D ∧
      ∀ n (p : Fin n ↪o ℚ) (s : Fin n ↪o κ), MatchOrbit G D (J ∘ p) (src ∘ s) := by
  obtain ⟨J,good,lift⟩ := dense_copy_of_orbit_indiscernible G D oligo src ind
  have sep {a b : ℚ} (h : a<b) : J a≠J b := by
    intro eq
    let p := ascendingPair h
    let s := (orderList κ 2).some
    obtain ⟨g,_,_,hm⟩ := lift 2 p s
    have v0 : g (J a)=src (s 0) := hm 0
    have v1 : g (J b)=src (s 1) := hm 1
    exact (by decide : (0 : Fin 2)≠1) (s.injective (src.injective (v0.symm.trans ((congrArg g eq).trans v1))))
  have inject : Function.Injective J := by
    intro i j h
    by_contra v
    rcases lt_or_gt_of_ne v with st|st
    · exact sep st h
    · exact sep st h.symm
  exact ⟨⟨J,inject⟩,good,lift⟩

#print axioms dense_copy_of_orbit_indiscernible
#print axioms dense_copy_of_injective_orbit_indiscernible
end KiwiLean.R418
