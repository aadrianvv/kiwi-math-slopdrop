import KiwiLean.P25a.FrameTheorem

/-! R407, PATCHES §4. Short orbit comparisons and finite tests across
a cut. Their transport needs only a finite assignment, so the extraction
argument does not have to move an entire indiscernible sequence. -/

namespace KiwiLean.P25a
open Finset KiwiLean.R418
set_option autoImplicit false

variable {α ι κ τ : Type*} [LinearOrder ι] [LinearOrder κ]
    {G : GroupOn α} {I : ι → α} {J : κ → α} {y z : α} {k : ℕ}

theorem translate_test {x x' v v' : τ → α} (g : G) (gy : g.val y = z)
    (gx : ∀ i, g.val (x i) = v i) (gx' : ∀ i, g.val (x' i) = v' i)
    (h : MatchOrbit G {y} x x') : MatchOrbit G {z} v v' := by
  obtain ⟨f,hf,fix,d⟩ := h
  refine ⟨_,(g*(⟨f,hf⟩ : G)*g⁻¹).property,?_,?_⟩
  · intro a ha
    change g.val (f (g.val.symm a)) = a
    rw [mem_singleton.mp ha,← gy,g.val.symm_apply_apply,fix _ (mem_singleton_self _)]
  · intro i
    change g.val (f (g.val.symm (v i))) = v' i
    rw [← gx,g.val.symm_apply_apply,d,gx']

theorem transfer_ind {S : Set ι} {T : Set κ} (g : G) (gy : g.val y = z)
    (e : κ ↪o ι) (ge : ∀ i, g.val (I (e i)) = J i)
    (sub : ∀ i ∈ T, e i ∈ S) (h : OrbitIndiscernibleOn G I S {y}) :
    OrbitIndiscernibleOn G J T {z} := by
  intro n p q hp hq
  exact translate_test g gy (fun j => ge (p j)) (fun j => ge (q j))
    (h n (p.trans e) (q.trans e) (fun j => sub _ (hp j)) (fun j => sub _ (hq j)))

theorem lift_list {m : ℕ} (e : κ ↪o ι) (p : Fin m ↪o ι) (S : Set κ)
    (h : ∀ i, p i ∈ e '' S) :
    ∃ r : Fin m ↪o κ, (∀ i, r i ∈ S) ∧ ∀ i, e (r i) = p i := by
  choose r hr d using h
  have sm : StrictMono r := by
    intro i j ij
    apply e.lt_iff_lt.mp
    rw [d,d]
    exact p.strictMono ij
  exact ⟨OrderEmbedding.ofStrictMono _ sm,hr,d⟩

theorem image_ind {S : Set κ} (g : G) (gy : g.val y = z) (e : κ ↪o ι)
    (ge : ∀ i, g.val (J i) = I (e i)) (h : OrbitIndiscernibleOn G J S {y}) :
    OrbitIndiscernibleOn G I (e '' S) {z} := by
  intro n p q hp hq
  obtain ⟨r,hr,er⟩ := lift_list e p S hp
  obtain ⟨s,hs,es⟩ := lift_list e q S hq
  exact translate_test g gy (fun i => (ge (r i)).trans (congrArg I (er i)))
    (fun i => (ge (s i)).trans (congrArg I (es i))) (h n r s hr hs)

def Quiet (G : GroupOn α) (I : ι → α) (y : α) (T : Set ι) (k : ℕ) :=
  ∀ m ≤ k, ∀ p q : Fin m ↪o ι, (∀ i, p i ∈ T) → (∀ i, q i ∈ T) →
    MatchOrbit G {y} (I ∘ p) (I ∘ q)

def Tracks (G : GroupOn α) (I : ι → α) (y : α) (a : ι) (k : ℕ) :=
  ∀ p q : Fin k ↪o ι, (∀ i, p i < a) → (∀ i, a < q i) →
    ¬OrbitIndiscernibleOn G I (Set.range p ∪ Set.range q) {y}

theorem Quiet.transport {S : Set ι} {T : Set κ} (h : Quiet G I y S k)
    (g : G) (gy : g.val y = z) (e : κ ↪o ι) (ge : ∀ i, g.val (I (e i)) = J i)
    (sub : ∀ i ∈ T, e i ∈ S) : Quiet G J z T k :=
  fun m le p q hp hq => translate_test g gy (fun j => ge (p j)) (fun j => ge (q j))
    (h m le (p.trans e) (q.trans e) (fun j => sub _ (hp j)) (fun j => sub _ (hq j)))

theorem Tracks.transport {a : κ} (g : G) (gy : g.val y = z) (e : κ ↪o ι)
    (ge : ∀ i, g.val (I (e i)) = J i) (h : Tracks G I y (e a) k) :
    Tracks G J z a k := by
  intro p q hp hq good
  apply h (p.trans e) (q.trans e) (fun i => e.strictMono (hp i)) (fun i => e.strictMono (hq i))
  have lift := image_ind (I := I) g⁻¹ (g.val.symm_apply_eq.mpr gy.symm) e
    (fun i => g.val.symm_apply_eq.mpr (ge i).symm) good
  rw [Set.image_union,← Set.range_comp,← Set.range_comp] at lift
  exact lift

theorem Tracks.persistent {a : ℚ} {J : ℚ → α} (h : Tracks G J y a k) :
    y ∈ PersistentPatch G J := by
  intro E good
  obtain ⟨P,hP,cP⟩ := ((Set.Iio_infinite a).sdiff E.finite_toSet).exists_subset_card_eq k
  obtain ⟨Q,hQ,cQ⟩ := ((Set.Ioi_infinite a).sdiff E.finite_toSet).exists_subset_card_eq k
  apply h (P.orderEmbOfFin cP) (Q.orderEmbOfFin cQ)
    (fun i => (hP (P.orderEmbOfFin_mem cP i)).1) (fun i => (hQ (Q.orderEmbOfFin_mem cQ i)).1)
  apply good.mono
  rw [range_orderEmbOfFin,range_orderEmbOfFin]
  exact fun _ h => h.elim (fun a => (hP a).2) (fun a => (hQ a).2)

#print axioms Tracks.persistent
end KiwiLean.P25a
