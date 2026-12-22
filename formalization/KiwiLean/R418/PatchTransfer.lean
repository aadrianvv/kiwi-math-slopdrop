import KiwiLean.R418.ExteriorRamsey
import KiwiLean.R418.ComponentCompression

/-! R418 §5, Lemma 3. Persistent failure over a point has finite witnesses;
send all witnesses for a finite set into the Ramsey-homogeneous receiving
list. No infinite-exterior automorphism or global colour numbering is used. -/
namespace KiwiLean.R418

open Finset
variable {α ι : Type*} [LinearOrder ι]
variable {G : Subgroup (Equiv.Perm α)} {I : ι → α}

lemma OrbitIndiscernibleOn.mono {J J' : Set ι} {D : Finset α}
    (h : OrbitIndiscernibleOn G I J D) (hle : J' ⊆ J) : OrbitIndiscernibleOn G I J' D :=
  fun n p q hp hq => h n p q (fun j => hle (hp j)) (fun j => hle (hq j))

/-- The nonindiscernibility of an entire index set is witnessed already
on a finite subset. -/
theorem finite_failure {J : Set ι} {D : Finset α} (h : ¬ OrbitIndiscernibleOn G I J D) :
    ∃ V : Finset ι, (↑V : Set ι) ⊆ J ∧ ¬OrbitIndiscernibleOn G I (↑V : Set ι) D := by
  classical
  unfold OrbitIndiscernibleOn at h
  push Not at h
  obtain ⟨n,p,q,hp,hq,hbad⟩ := h
  refine ⟨indexBlock p ∪ indexBlock q,?_,?_⟩
  · intro j hj
    exact (mem_union.mp hj).elim (fun h => indexBlock_subset hp h) (fun h => indexBlock_subset hq h)
  · intro h
    exact hbad (h n p q (fun j => mem_union_left _ (indexBlock_mem p j))
      (fun j => mem_union_right _ (indexBlock_mem q j)))

/-- Pull a singleton-parameter matching back by conjugation through an
order-preserving transport of two finite lists. -/
theorem indiscernible_pullback {A B : Finset ι} (e : A ≃o B)
    (g : Equiv.Perm α) (hg : g ∈ G) (hmap : ∀ i : A, g (I i) = I (e i))
    {x : α} (hB : OrbitIndiscernibleOn G I (↑B : Set ι) {g x}) :
    OrbitIndiscernibleOn G I (↑A : Set ι) {x} := by
  intro n p q hp hq
  let transport (r : Fin n ↪o ι) (hr : ∀ j, r j ∈ A) : Fin n ↪o ι :=
    ((RelEmbedding.codRestrict (↑A : Set ι) r hr).trans e.toOrderEmbedding).trans
      (OrderEmbedding.subtype (· ∈ B))
  have inB (r : Fin n ↪o ι) (hr : ∀ j, r j ∈ A) (j : Fin n) : transport r hr j ∈ B :=
    (e ⟨r j,hr j⟩).property
  have move (r : Fin n ↪o ι) (hr : ∀ j, r j ∈ A) (j : Fin n) :
      g (I (r j)) = I (transport r hr j) := hmap ⟨r j,hr j⟩
  obtain ⟨k,hk,hfix,hmatch⟩ := hB n _ _ (inB p hp) (inB q hq)
  refine ⟨g⁻¹*(k*g),G.mul_mem (G.inv_mem hg) (G.mul_mem hk hg),?_,?_⟩
  · intro z hz
    obtain rfl := mem_singleton.mp hz
    change g.symm (k (g z)) = z
    rw [hfix (g z) (mem_singleton_self _),g.symm_apply_apply]
  · intro j
    change g.symm (k (g (I (p j)))) = I (q j)
    have h := hmatch j
    change k (I (transport p hp j)) = I (transport q hq j) at h
    rw [move p hp j,h,← move q hq j,g.symm_apply_apply]

/-- Lemma 3 in the direction in which infinitely many sequence terms lie
in T. Inputs are exactly the relevant earlier conclusions: indiscernibility
after finite exterior deletion (§3), the uniform finite-exterior tuple
bounds (Lemma 1), and infinite contact (Lemma 2). -/
theorem persistent_patch_transfers (I : ι ↪ α) (T : Set α)
    (remove : ∀ D : Finset α, (∀ a ∈ D, a ∉ PersistentPatch G (I : ι → α)) →
      ∃ E : Finset ι, OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D)
    (K : ℕ → ℕ) (bound : ∀ n, PatchBound G T n (K n))
    (contact : (I ⁻¹' T).Infinite) :
    Transfers G (PersistentPatch G (I : ι → α)) T := by
  classical
  intro W
  let S := PersistentPatch G (I : ι → α)
  let Y := W.filter (· ∈ S)
  let D := W.filter (· ∉ S)
  obtain ⟨E,hE⟩ := remove D (fun _ h => (mem_filter.mp h).2)
  have failure (y : Y) : ∃ V : Finset ι, (↑V : Set ι) ⊆ (↑E : Set ι)ᶜ ∧
      ¬OrbitIndiscernibleOn G I (↑V : Set ι) {y.val} :=
    finite_failure ((show y.val ∈ PersistentPatch G (I : ι → α) from
      (mem_filter.mp y.property).2) E)
  choose V hV hv using failure
  let A := Y.attach.biUnion V
  have cover (y : Y) : V y ⊆ A := fun _ h => mem_biUnion.mpr ⟨y,Y.mem_attach _,h⟩
  have avoid : (↑A : Set ι) ⊆ (↑E : Set ι)ᶜ := by
    intro j hj
    obtain ⟨y,_,hy⟩ := mem_biUnion.mp hj
    exact hV y hy
  let J := I ⁻¹' T \ (↑E : Set ι)
  have inf : J.Infinite := contact.sdiff E.finite_toSet
  obtain ⟨B,hB,hcard,hom⟩ := exterior_homogeneous_list I T K bound inf
    (fun _ h => h.1) A.card
  let a := A.orderIsoOfFin rfl
  let b := B.orderIsoOfFin hcard
  let e : A ≃o B := a.symm.trans b
  obtain ⟨g,hg,hfix,hmatch⟩ := hE A.card (A.orderEmbOfFin rfl) (B.orderEmbOfFin hcard)
    (fun j => avoid (A.orderEmbOfFin_mem rfl j)) (fun j => (hB (B.orderEmbOfFin_mem hcard j)).2)
  have he (i : A) : g (I i) = I (e i) := by
    have hi := hmatch (a.symm i)
    change g (I ((a (a.symm i)).val)) = I ((b (a.symm i)).val) at hi
    rw [a.apply_symm_apply] at hi
    exact hi
  refine ⟨g,hg,fun x hx => ⟨?_,fun h => hfix _ (mem_filter.mpr ⟨hx,h⟩)⟩⟩
  intro hS
  by_contra outside
  let y : Y := ⟨x,mem_filter.mpr ⟨hx,hS⟩⟩
  apply hv y
  exact (indiscernible_pullback e g hg he (hom {g x}
    (fun a ha => (mem_singleton.mp ha).symm ▸ outside))).mono (cover y)

end KiwiLean.R418
