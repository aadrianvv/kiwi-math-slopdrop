import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.SymmDiff

import Mathlib.InformationTheory.Hamming
namespace KiwiLean.Wave27_8

variable {V : Type*} [DecidableEq V]

/-- Three equicardinal sets intersecting pairwise in codimension one cannot
have an element of the third outside the first two unless all intersections coincide. -/
theorem inter_eq_of_outside {A B C : Finset V} {k : ℕ} (hC : C.card = k + 1)
    (hAB : (A ∩ B).card = k) (hAC : (A ∩ C).card = k)
    (hBC : (B ∩ C).card = k) {c : V} (hc : c ∈ C) (hco : c ∉ A ∪ B) :
    A ∩ C = A ∩ B ∧ B ∩ C = A ∩ B := by
  have hcA : c ∉ A := fun h => hco (Finset.mem_union.mpr (Or.inl h))
  have hcB : c ∉ B := fun h => hco (Finset.mem_union.mpr (Or.inr h))
  have he : (C.erase c).card = k := by rw [Finset.card_erase_of_mem hc, hC]; simp
  have hAe : A ∩ C = C.erase c := Finset.eq_of_subset_of_card_le (by
    intro x hx
    have hh := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hcA (h ▸ hh.1), hh.2⟩) (by omega)
  have hBe : B ∩ C = C.erase c := Finset.eq_of_subset_of_card_le (by
    intro x hx
    have hh := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨fun h => hcB (h ▸ hh.1), hh.2⟩) (by omega)
  have heAB : C.erase c = A ∩ B := Finset.eq_of_subset_of_card_le (by
    intro x hx
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (hAe.symm ▸ hx)).1,
      (Finset.mem_inter.mp (hBe.symm ▸ hx)).1⟩) (by omega)
  exact ⟨hAe.trans heAB, hBe.trans heAB⟩

/-- A new label is the union of any two predecessor labels. The only possible
obstruction would give three distinct predecessors with a common lower neighbor. -/
theorem union_of_two_predecessors {I : Type*} (p q : I) (hpq : p ≠ q)
    (S : I → Finset V) (k : ℕ) (hcard : ∀ i, (S i).card = k + 1)
    (hpair : ∀ i j, i ≠ j → (S i ∩ S j).card = k)
    (hno : ∀ i j l, i ≠ j → i ≠ l → j ≠ l →
      S i ∩ S l = S i ∩ S j → S j ∩ S l = S i ∩ S j → False) :
    (S p ∪ S q).card = k + 2 ∧ ∀ i, S i ⊆ S p ∪ S q := by
  refine ⟨?_, ?_⟩
  · have h := Finset.card_union_add_card_inter (S p) (S q)
    rw [hcard p, hcard q, hpair p q hpq] at h
    omega
  · intro i x hx
    classical
    by_cases hip : p = i
    · exact Finset.mem_union.mpr (Or.inl (hip.symm ▸ hx))
    by_cases hiq : q = i
    · exact Finset.mem_union.mpr (Or.inr (hiq.symm ▸ hx))
    by_contra hn
    obtain ⟨h1, h2⟩ := inter_eq_of_outside (hcard i) (hpair p q hpq)
      (hpair p i hip) (hpair q i hiq) hx hn
    exact hno p q i hpq hip hiq h1 h2


section RootDistances
variable {G : SimpleGraph V} {o : V}

def RootMedian (G : SimpleGraph V) (o x y m : V) : Prop :=
  G.dist o x = G.dist o m + G.dist m x ∧
  G.dist o y = G.dist o m + G.dist m y ∧
  G.dist x y = G.dist x m + G.dist m y

def Pred (G : SimpleGraph V) (o p v : V) : Prop :=
  G.Adj p v ∧ G.dist o p + 1 = G.dist o v

omit [DecidableEq V] in theorem adj_pred_or_pred (hc : G.Connected)
    (hm : ∀ x y, ∃! m, RootMedian G o x y m)
    {x y : V} (he : G.Adj x y) : Pred G o x y ∨ Pred G o y x := by
  obtain ⟨m, hm, _⟩ := hm x y
  have hd := SimpleGraph.dist_eq_one_iff_adj.mpr he
  obtain ⟨h1,h2,h3⟩ := hm
  by_cases hx : G.dist x m = 0
  · have hmx : x = m := hc.dist_eq_zero_iff.mp hx
    subst m
    exact Or.inl ⟨he, by omega⟩
  · have hy : G.dist m y = 0 := by omega
    have hmy : m = y := hc.dist_eq_zero_iff.mp hy
    subst m
    rw [G.dist_comm (u := y) (v := x)] at h1
    exact Or.inr ⟨he.symm, by omega⟩

omit [DecidableEq V] in theorem first_descending_step (hc : G.Connected) {v m : V}
    (hm : G.dist o v = G.dist o m + G.dist v m)
    (hne : v ≠ m) : ∃ p, Pred G o p v ∧ G.dist v m = 1 + G.dist p m := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist v m
  cases w with
  | nil => exact (hne rfl).elim
  | @cons _ p _ hp w =>
    have hvp : G.dist v p = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp
    have hpv : G.dist p v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hp.symm
    have hpm := G.dist_le w
    have htri1 : G.dist v m ≤ G.dist v p + G.dist p m := hc.dist_triangle
    have htri2 : G.dist o v ≤ G.dist o p + G.dist p v := hc.dist_triangle
    have htri3 : G.dist o p ≤ G.dist o m + G.dist m p := hc.dist_triangle
    rw [G.dist_comm (u := m) (v := p)] at htri3
    rw [SimpleGraph.Walk.length_cons] at hw
    exact ⟨p, ⟨hp.symm, by omega⟩, by omega⟩

omit [DecidableEq V] in theorem common_lower (hc : G.Connected)
    (hm : ∀ x y, ∃! m, RootMedian G o x y m)
    {p q v : V} (hp : Pred G o p v) (hq : Pred G o q v)
    (hne : p ≠ q) :
    ∃! m, Pred G o m p ∧ Pred G o m q := by
  obtain ⟨m, hm', hu⟩ := hm p q
  obtain ⟨hm1,hm2,hm3⟩ := hm'
  have hmpq : G.dist m p = G.dist m q := by
    have := hp.2
    have := hq.2
    omega
  have hsym := G.dist_comm (u := p) (v := m)
  have hpv := SimpleGraph.dist_eq_one_iff_adj.mpr hp.1
  have hvq := SimpleGraph.dist_eq_one_iff_adj.mpr hq.1.symm
  have ht : G.dist p q ≤ G.dist p v + G.dist v q := hc.dist_triangle
  have hn : G.dist p q ≠ 0 := fun h => hne (hc.dist_eq_zero_iff.mp h)
  have he1 : G.dist m p = 1 := by omega
  have he2 : G.dist m q = 1 := by omega
  refine ⟨m, ⟨⟨SimpleGraph.dist_eq_one_iff_adj.mp he1, by omega⟩,
    ⟨SimpleGraph.dist_eq_one_iff_adj.mp he2, by omega⟩⟩, ?_⟩
  intro t ht
  have ht1 := SimpleGraph.dist_eq_one_iff_adj.mpr ht.1.1
  have ht2 := SimpleGraph.dist_eq_one_iff_adj.mpr ht.2.1
  have ht3 := SimpleGraph.dist_eq_one_iff_adj.mpr ht.1.1.symm
  have ht4 := ht.1.2
  have ht5 := ht.2.2
  exact hu t ⟨by omega, by omega, by omega⟩

end RootDistances

open scoped symmDiff

theorem hamming_balance (A B : Finset V) :
    (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by
  have hd : Disjoint (A \ B) (B \ A) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  change ((A \ B) ∪ (B \ A)).card + _ = _
  rw [Finset.card_union_of_disjoint hd, Finset.card_sdiff, Finset.card_sdiff,
    Finset.inter_comm B A]
  have h1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := A) (s₂ := B))
  have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := B))
  omega

theorem inter_erase_of_subset {A B : Finset V} {a : V} (ha : a ∈ B)
    (han : a ∉ A) (hsub : A ⊆ B) (hcard : A.card + 1 = B.card) :
    A = B.erase a := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => han (h ▸ hx), hsub hx⟩
  · rw [Finset.card_erase_of_mem ha]; omega

theorem hamming_erase_step {B X : Finset V} {a : V} (ha : a ∈ B) :
    (B.erase a ∆ X).card + 1 = (B ∆ X).card + 2 * (if a ∈ X then 1 else 0) := by
  have hu : B.card ≠ 0 := Finset.card_ne_zero.mpr ⟨a, ha⟩
  have hB := hamming_balance B X
  have hE := hamming_balance (B.erase a) X
  rw [Finset.card_erase_of_mem ha] at hE
  have he : B.erase a ∩ X = (B ∩ X).erase a := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  rw [he] at hE
  by_cases hx : a ∈ X
  · have hm : a ∈ B ∩ X := Finset.mem_inter.mpr ⟨ha,hx⟩
    have hn : (B ∩ X).card ≠ 0 := Finset.card_ne_zero.mpr ⟨a, hm⟩
    rw [Finset.card_erase_of_mem hm] at hE
    simp only [ite_eq_left hx]
    omega
  · rw [Finset.erase_eq_of_notMem (fun h => hx (Finset.mem_inter.mp h).2)] at hE
    simp only [ite_eq_right hx]; omega


theorem new_layer_distance {G : SimpleGraph V} {o v x : V}
    (hc : G.Connected) (hm : ∀ a b, ∃! m, RootMedian G o a b m)
    (L X : Finset V) (S : V → Finset V)
    (a : {p // Pred G o p v} → V)
    (ha : ∀ p, a p ∈ L)
    (hlabel : ∀ p, S p.val = L.erase (a p))
    (hinj : Function.Injective a)
    (hs : ∀ p : {p // Pred G o p v}, G.dist p.val x = (S p.val ∆ X).card)
    (hmedlabel : ∀ (p : {p // Pred G o p v}) m, RootMedian G o p.val x m →
      S m = S p.val ∩ X)
    (hfirst : ∃ p : {p // Pred G o p v}, G.dist v x = 1 + G.dist p.val x)
    (hchoice : (∃ p, a p ∉ X) ∨ ∃ p q : {p // Pred G o p v}, p ≠ q) :
    G.dist v x = (L ∆ X).card := by
  let d := (L ∆ X).card
  have hd (p : {p // Pred G o p v}) :
      1 + G.dist p.val x = d + 2 * (if a p ∈ X then 1 else 0) := by
    have hh := hamming_erase_step (X := X) (ha p)
    rw [hs p, hlabel p]
    omega
  obtain ⟨r, hr⟩ := hfirst
  have hmin (p : {p // Pred G o p v}) : G.dist v x ≤ 1 + G.dist p.val x := by
    have h := hc.dist_triangle (u := v) (v := p.val) (w := x)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr p.property.1.symm] at h
    exact h
  have hlo : d ≤ G.dist v x := by have := hd r; omega
  by_contra hne
  change G.dist v x ≠ d at hne
  have hall (p : {p // Pred G o p v}) : a p ∈ X := by
    by_contra hp
    have hp' := hd p
    have hb := hmin p
    simp only [ite_eq_right hp] at hp'
    omega
  rcases hchoice with ⟨p,hp⟩ | ⟨p,q,hpq⟩
  · exact hp (hall p)
  have heq (p : {p // Pred G o p v}) : G.dist v x = 1 + G.dist p.val x := by
    have hd1 := hd p
    have hd2 := hd r
    simp only [ite_eq_left (hall p)] at hd1
    simp only [ite_eq_left (hall r)] at hd2
    omega
  have liftmed (p : {p // Pred G o p v}) (m : V) (h : RootMedian G o p.val x m) :
      RootMedian G o v x m := by
    obtain ⟨hm1, hm2, hm3⟩ := h
    have h1 := p.property.2
    have h2 := SimpleGraph.dist_eq_one_iff_adj.mpr p.property.1.symm
    have h3 := hc.dist_triangle (u := v) (v := p.val) (w := m)
    have h4 := hc.dist_triangle (u := v) (v := m) (w := x)
    have h5 := heq p
    have h6 := G.dist_comm (u := m) (v := p.val)
    have h7 := G.dist_comm (u := m) (v := v)
    exact ⟨by omega, hm2, by omega⟩
  obtain ⟨u, hu, _⟩ := hm p.val x
  obtain ⟨w, hw, _⟩ := hm q.val x
  obtain ⟨z, _, hz⟩ := hm v x
  have huw : u = w := (hz u (liftmed p u hu)).trans (hz w (liftmed q w hw)).symm
  have hlu := hmedlabel p u hu
  have hlw := hmedlabel q w hw
  rw [hlabel p] at hlu
  rw [hlabel q] at hlw
  have hA : a p ∉ S u := by rw [hlu]; simp
  have hB : a p ∈ S w := by
    rw [hlw]
    exact Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr
      ⟨fun h => hpq (hinj h), ha p⟩, hall p⟩
  exact hA (huw.symm ▸ hB)


theorem labels_include_below {G : SimpleGraph V} {o : V} (hc : G.Connected)
    (S : V → Finset V) {n : ℕ}
    (hpred : ∀ {p v}, G.dist o v ≤ n → Pred G o p v → S p ⊆ S v)
    {m v : V} (hv : G.dist o v ≤ n)
    (hm : G.dist o v = G.dist o m + G.dist m v) : S m ⊆ S v := by
  let P (k : ℕ) := ∀ v, G.dist o v = k → G.dist o v ≤ n →
    G.dist o v = G.dist o m + G.dist m v → S m ⊆ S v
  have main (k : ℕ) : P k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hk hv hm
      by_cases he : v = m
      · subst v; exact fun _ h => h
      · have hv' : G.dist o v = G.dist o m + G.dist v m := by
          rwa [G.dist_comm (u := v) (v := m)]
        obtain ⟨p,hp,hd⟩ := first_descending_step hc hv' he
        have hp' := hp.2
        have hsym := G.dist_comm (u := p) (v := m)
        exact (ih (G.dist o p) (by omega) p rfl (by omega) (by omega)).trans (hpred hv hp)
  exact main _ v rfl hv hm

theorem median_label_is_inter {G : SimpleGraph V} {o : V} (hc : G.Connected)
    (S : V → Finset V) {n : ℕ}
    (hpred : ∀ {p v}, G.dist o v ≤ n → Pred G o p v → S p ⊆ S v)
    (hcard : ∀ v, G.dist o v ≤ n → (S v).card = G.dist o v)
    {x y m : V} (hx : G.dist o x ≤ n) (hy : G.dist o y ≤ n)
    (hd : G.dist x y = (S x ∆ S y).card)
    (hm : RootMedian G o x y m) : S m = S x ∩ S y := by
  obtain ⟨hm1,hm2,hm3⟩ := hm
  have hsym := G.dist_comm (u := x) (v := m)
  have hc' := hcard m (by omega)
  have hx' := hcard x hx
  have hy' := hcard y hy
  have hb := hamming_balance (S x) (S y)
  apply Finset.eq_of_subset_of_card_le _ (by omega)
  intro z hz
  exact Finset.mem_inter.mpr ⟨labels_include_below hc S hpred hx hm1 hz,
    labels_include_below hc S hpred hy hm2 hz⟩


def Layer {G : SimpleGraph V} (o : V) (n : ℕ) (S : V → Finset V) : Prop :=
  (∀ v, G.dist o v ≤ n → (S v).card = G.dist o v) ∧
  (∀ {p v}, G.dist o v ≤ n → Pred G o p v → S p ⊆ S v) ∧
  (∀ v a, G.dist o v ≤ n → a ∈ S v →
     G.dist o a ≤ G.dist o v ∧ (G.dist o a = G.dist o v → a = v)) ∧
  (∀ x y, G.dist o x ≤ n → G.dist o y ≤ n → G.dist x y = (S x ∆ S y).card)

def NoK23 (G : SimpleGraph V) : Prop :=
  ∀ (v w p q r : V), v ≠ w → p ≠ q → p ≠ r → q ≠ r →
    G.Adj v p → G.Adj v q → G.Adj v r →
    G.Adj w p → G.Adj w q → G.Adj w r → False

omit [DecidableEq V] in theorem pred_pair_dist {G : SimpleGraph V} {o v p q : V}
    (hc : G.Connected) (hm : ∀ a b, ∃! m, RootMedian G o a b m)
    (hp : Pred G o p v) (hq : Pred G o q v) (hne : p ≠ q) :
    G.dist p q = 2 := by
  obtain ⟨m, hm, _⟩ := hm p q
  obtain ⟨hm1,hm2,hm3⟩ := hm
  have hpv := SimpleGraph.dist_eq_one_iff_adj.mpr hp.1
  have hvq := SimpleGraph.dist_eq_one_iff_adj.mpr hq.1.symm
  have h1 := hp.2
  have h2 := hq.2
  have h3 := G.dist_comm (u := p) (v := m)
  have ht : G.dist p q ≤ G.dist p v + G.dist v q := hc.dist_triangle
  have hn : G.dist p q ≠ 0 := fun h => hne (hc.dist_eq_zero_iff.mp h)
  omega

theorem make_layer_label {G : SimpleGraph V} {o v : V}
    (hc : G.Connected) (hm : ∀ a b, ∃! m, RootMedian G o a b m)
    (hK : NoK23 G) {n : ℕ} {S : V → Finset V} (hS : Layer (G := G) o n S)
    (hv : G.dist o v = n + 1) :
    ∃ (L : Finset V) (a : {p // Pred G o p v} → V),
      L.card = n + 1 ∧
      (∀ p, a p ∈ L) ∧ (∀ p, S p.val = L.erase (a p)) ∧
      Function.Injective a ∧
      (∀ b ∈ L, G.dist o b ≤ n + 1 ∧ (G.dist o b = n + 1 → b = v)) ∧
      ((∀ p, a p = v) ∨ ∃ p q : {p // Pred G o p v}, p ≠ q) := by
  classical
  let I := {p // Pred G o p v}
  have rank (p : I) : G.dist o p.val = n := by have := p.property.2; omega
  have vne : v ≠ o := by
    intro he
    subst v
    simp at hv
  obtain ⟨u, hu, _⟩ := first_descending_step hc (o := o) (m := o) (v := v)
    (by rw [G.dist_comm (u := v) (v := o)]; simp) vne
  let p : I := ⟨u,hu⟩
  have hcard (i : I) : (S i.val).card = n := (hS.1 _ (rank i).le).trans (rank i)
  by_cases htwo : ∃ q : I, p ≠ q
  · obtain ⟨q,hpq⟩ := htwo
    have Ival (i j : I) (h : i ≠ j) : i.val ≠ j.val := fun e => h (Subtype.ext e)
    have hpair (i j : I) (he : i ≠ j) : (S i.val ∩ S j.val).card + 1 = n := by
      have hg := pred_pair_dist hc hm i.property j.property (Ival i j he)
      have hd := hS.2.2.2 i.val j.val (rank i).le (rank j).le
      have hb := hamming_balance (S i.val) (S j.val)
      rw [hcard i,hcard j] at hb
      omega
    have hn : n - 1 + 1 = n := by have := hpair p q hpq; omega
    have hpm (i j : I) (he : i ≠ j) :
        ∃ m, Pred G o m i.val ∧ Pred G o m j.val ∧ S m = S i.val ∩ S j.val := by
      have hd := pred_pair_dist hc hm i.property j.property (Ival i j he)
      obtain ⟨m, h, _⟩ := hm i.val j.val
      have h' := h
      obtain ⟨h1,h2,h3⟩ := h
      have hs := G.dist_comm (u := i.val) (v := m)
      have ri := rank i
      have rj := rank j
      exact ⟨m, ⟨SimpleGraph.dist_eq_one_iff_adj.mp (by omega), by omega⟩,
        ⟨SimpleGraph.dist_eq_one_iff_adj.mp (by omega), by omega⟩,
        median_label_is_inter hc S hS.2.1 hS.1 ri.le rj.le
          (hS.2.2.2 _ _ ri.le rj.le) h'⟩
    have hno (i j l : I) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
        (e1 : S i.val ∩ S l.val = S i.val ∩ S j.val)
        (_e2 : S j.val ∩ S l.val = S i.val ∩ S j.val) : False := by
      obtain ⟨m, hmi, hmj, hmS⟩ := hpm i j hij
      obtain ⟨m', hm'i, hm'l, hm'S⟩ := hpm i l hil
      have era : S m = S m' := hmS.trans (hm'S.trans e1).symm
      have r1 := rank i
      have r2 := hmi.2
      have r3 := hm'i.2
      have dia := hS.2.2.2 m m' (by omega) (by omega)
      rw [era] at dia
      have em : m = m' := hc.dist_eq_zero_iff.mp (by simpa using dia)
      have hmm : v ≠ m := by
        intro e
        have h := hv
        rw [e] at h
        omega
      exact hK v m i.val j.val l.val hmm (Ival i j hij) (Ival i l hil) (Ival j l hjl)
        i.property.1.symm j.property.1.symm l.property.1.symm hmi.1 hmj.1 (em.symm ▸ hm'l.1)
    let L := S p.val ∪ S q.val
    obtain ⟨hl, hsub⟩ := union_of_two_predecessors p q hpq (fun i => S i.val) (n-1)
      (fun i => (hcard i).trans hn.symm) (fun i j he => by have := hpair i j he; omega) hno
    have hL : L.card = n + 1 := by change L.card = n - 1 + 2 at hl; omega
    have hex (i : I) : ∃ b, b ∈ L ∧ b ∉ S i.val := by
      by_contra he
      push Not at he
      have hh := Finset.card_le_card he
      rw [hL, hcard i] at hh
      omega
    choose a ha han using hex
    have hlabel (i : I) : S i.val = L.erase (a i) :=
      inter_erase_of_subset (ha i) (han i) (hsub i) (by rw [hcard i,hL])
    have hinj : Function.Injective a := by
      intro i j e
      have h1 := hlabel i
      rw [e, ← hlabel j] at h1
      have h2 := hS.2.2.2 i.val j.val (rank i).le (rank j).le
      rw [h1] at h2
      apply Subtype.ext
      exact hc.dist_eq_zero_iff.mp (by simpa using h2)
    refine ⟨L, a, hL, ha, hlabel, hinj, ?_, Or.inr ⟨p,q,hpq⟩⟩
    intro b hb
    rcases Finset.mem_union.mp hb with hh | hh
    · have h := (hS.2.2.1 _ _ (rank p).le hh).1
      have := rank p
      exact ⟨by omega, fun h' => (show False by omega).elim⟩
    · have h := (hS.2.2.1 _ _ (rank q).le hh).1
      have := rank q
      exact ⟨by omega, fun h' => (show False by omega).elim⟩
  · push Not at htwo
    have hvi : v ∉ S p.val := by
      intro hv'
      have h := (hS.2.2.1 _ _ (rank p).le hv').1
      have := rank p
      omega
    refine ⟨insert v (S p.val), fun _ => v, ?_, fun _ => Finset.mem_insert_self _ _, ?_, ?_,
      ?_, Or.inl (fun _ => rfl)⟩
    · rw [Finset.card_insert_of_notMem hvi, hcard p]
    · intro i
      rw [← htwo i, Finset.erase_insert hvi]
    · intro i j _
      exact (htwo i).symm.trans (htwo j)
    · intro b hb
      rcases Finset.mem_insert.mp hb with he | hb
      · subst b; exact ⟨hv.le, fun _ => rfl⟩
      · have h := (hS.2.2.1 _ _ (rank p).le hb).1
        have := rank p
        exact ⟨by omega, fun h' => (show False by omega).elim⟩


theorem extend_layer {G : SimpleGraph V} {o : V} (hc : G.Connected)
    (hm : ∀ a b, ∃! m, RootMedian G o a b m)
    (hK : NoK23 G) {n : ℕ} {S : V → Finset V} (hS : Layer (G := G) o n S) :
    ∃ T : V → Finset V, Layer (G := G) o (n + 1) T := by
  classical
  choose L a hL using fun v : {v // G.dist o v = n + 1} =>
    make_layer_label hc hm hK hS v.property
  let T (v : V) := if h : G.dist o v = n+1 then L ⟨v,h⟩ else S v
  have tnew (v : V) (hv : G.dist o v = n+1) : T v = L ⟨v,hv⟩ := by
    simp [T, hv]
  have told (v : V) (hv : G.dist o v ≤ n) : T v = S v := by
    have hne : G.dist o v ≠ n+1 := by omega
    simp [T, hne]
  have tcard (v : V) (hv : G.dist o v ≤ n+1) : (T v).card = G.dist o v := by
    by_cases h : G.dist o v = n+1
    · rw [tnew v h,h]; exact (hL ⟨v,h⟩).1
    · rw [told v (by omega)]; exact hS.1 v (by omega)
  have tpred {p v : V} (hvr : G.dist o v ≤ n+1) (hp : Pred G o p v) : T p ⊆ T v := by
    have h := hp.2
    rw [told p (by omega)]
    by_cases h' : G.dist o v = n+1
    · rw [tnew v h', (hL ⟨v,h'⟩).2.2.1 ⟨p,hp⟩]
      exact Finset.erase_subset _ _
    · rw [told v (by omega)]
      exact hS.2.1 (by omega) hp
  have tbirth (v b : V) (hv : G.dist o v ≤ n+1) (hb : b ∈ T v) :
      G.dist o b ≤ G.dist o v ∧ (G.dist o b = G.dist o v → b = v) := by
    by_cases h : G.dist o v = n+1
    · rw [tnew v h] at hb
      rw [h]; exact (hL ⟨v,h⟩).2.2.2.2.1 b hb
    · rw [told v (by omega)] at hb
      exact hS.2.2.1 v b (by omega) hb
  have tstep (v x : V) (hv : G.dist o v = n+1) (hx : G.dist o x ≤ n+1)
      (hne : v ≠ x)
      (hbelow : ∀ p : {p // Pred G o p v}, G.dist p.val x = (T p.val ∆ T x).card) :
      G.dist v x = (T v ∆ T x).card := by
    let Vn : {z // G.dist o z = n+1} := ⟨v,hv⟩
    have spec := hL Vn
    have tpold (p : {p // Pred G o p v}) : T p.val = S p.val := by
      have hh := p.property.2
      exact told _ (by omega)
    rw [tnew v hv]
    apply new_layer_distance hc hm _ (T x) T (a Vn) spec.2.1 ?_
      spec.2.2.2.1 hbelow ?_ ?_ ?_
    · intro p
      rw [tpold p]
      exact spec.2.2.1 p
    · intro p m hp
      have hh := p.property.2
      exact median_label_is_inter hc T tpred tcard (by omega) hx (hbelow p) hp
    · obtain ⟨m, hm, _⟩ := hm v x
      obtain ⟨hm1,hm2,hm3⟩ := hm
      have hvm : v ≠ m := by
        intro he
        subst m
        exact hne (hc.dist_eq_zero_iff.mp (by omega))
      have hs := G.dist_comm (u := v) (v := m)
      obtain ⟨p, hp, hpd⟩ := first_descending_step hc (show
        G.dist o v = G.dist o m + G.dist v m by omega) hvm
      have ht1 : G.dist v x ≤ G.dist v p + G.dist p x := hc.dist_triangle
      have ht2 : G.dist p x ≤ G.dist p m + G.dist m x := hc.dist_triangle
      have ht3 := SimpleGraph.dist_eq_one_iff_adj.mpr hp.1.symm
      exact ⟨⟨p,hp⟩, by change G.dist v x = 1 + G.dist p x; omega⟩
    · rcases spec.2.2.2.2.2 with he | he
      · obtain ⟨p,_,_⟩ := first_descending_step hc
          (o := o) (m := o) (v := v) (by rw [G.dist_comm (u := v) (v := o)]; simp)
          (by intro h; subst v; simp at hv)
        rename_i hp hp'
        let P : {p // Pred G o p v} := ⟨p,hp⟩
        refine Or.inl ⟨P, ?_⟩
        rw [he P]
        intro hb
        obtain ⟨h1,h2⟩ := tbirth x v hx hb
        exact hne (h2 (by omega))
      · exact Or.inr he
  have tlow (x y : V) (hx : G.dist o x ≤ n) (hy : G.dist o y ≤ n) :
      G.dist x y = (T x ∆ T y).card := by
    rw [told x hx, told y hy]
    exact hS.2.2.2 x y hx hy
  have tmix (v x : V) (hv : G.dist o v = n+1) (hx : G.dist o x ≤ n) :
      G.dist v x = (T v ∆ T x).card := by
    apply tstep v x hv (by omega) (by intro h; subst v; omega)
    intro p
    have hh := p.property.2
    exact tlow p.val x (by omega) hx
  refine ⟨T, tcard, tpred, tbirth, ?_⟩
  intro x y hx hy
  by_cases hxn : G.dist o x = n+1
  · by_cases hyn : G.dist o y = n+1
    · by_cases he : x = y
      · subst y; simp
      · apply tstep x y hxn hy he
        intro p
        rw [G.dist_comm (u := p.val) (v := y), symmDiff_comm]
        have hh := p.property.2
        exact tmix y p.val hyn (by omega)
    · exact tmix x y hxn (by omega)
  · by_cases hyn : G.dist o y = n+1
    · rw [G.dist_comm (u := x) (v := y), symmDiff_comm]
      exact tmix y x hyn (by omega)
    · exact tlow x y (by omega) (by omega)

/-- A finite K₂,₃-free graph with a medico vertex has an isometric Hamming labeling. -/
theorem partial_cube_labeling [Finite V] {G : SimpleGraph V} {o : V}
    (hc : G.Connected) (hm : ∀ x y, ∃! m, RootMedian G o x y m)
    (hK : NoK23 G) :
    ∃ S : V → Finset V, (∀ x, (S x).card = G.dist o x) ∧
      ∀ x y, G.dist x y = (S x ∆ S y).card := by
  classical
  let _ := Fintype.ofFinite V
  have hex (n : ℕ) : ∃ S : V → Finset V, Layer (G := G) o n S := by
    induction n with
    | zero =>
      refine ⟨fun _ => ∅, ?_, ?_, ?_, ?_⟩
      · intro v hv; exact (Nat.le_zero.mp hv).symm
      · intros; simp
      · intros v b h hb; simp at hb
      · intro x y hx hy
        have h1 : o = x := hc.dist_eq_zero_iff.mp (by omega)
        have h2 : o = y := hc.dist_eq_zero_iff.mp (by omega)
        subst x; subst y; simp
    | succ n ih =>
      obtain ⟨S,hS⟩ := ih
      exact extend_layer hc hm hK hS
  obtain ⟨S,hS⟩ := hex (Finset.univ.sup (G.dist o))
  have hr (x : V) : G.dist o x ≤ Finset.univ.sup (G.dist o) :=
    Finset.le_sup (f := G.dist o) (Finset.mem_univ x)
  exact ⟨S, fun x => hS.1 x (hr x), fun x y => hS.2.2.2 x y (hr x) (hr y)⟩

#print axioms partial_cube_labeling


omit [DecidableEq V] in
/-- The labeling gives an actual injective map to the Boolean cube, with Hamming distance. -/
theorem partial_cube_embedding [Fintype V] {G : SimpleGraph V} {o : V}
    (hc : G.Connected) (hm : ∀ x y, ∃! m, RootMedian G o x y m)
    (hK : NoK23 G) :
    ∃ f : V ↪ (V → Bool), ∀ x y, G.dist x y = hammingDist (f x) (f y) := by
  classical
  obtain ⟨S, _, hd⟩ := partial_cube_labeling hc hm hK
  let f (x b : V) : Bool := decide (b ∈ S x)
  have he (x y : V) : G.dist x y = hammingDist (f x) (f y) := by
    rw [hd x y, hammingDist]
    congr 1
    ext b
    simp [f, Finset.mem_symmDiff]
    tauto
  refine ⟨⟨f, ?_⟩, he⟩
  intro x y heq
  apply hc.dist_eq_zero_iff.mp
  rw [he x y, heq, hammingDist_self]

#print axioms partial_cube_embedding

end KiwiLean.Wave27_8
