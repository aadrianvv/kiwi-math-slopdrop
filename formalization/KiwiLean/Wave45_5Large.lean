module

public import KiwiLean.Wave45_5Layers
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases

/-! The 31- and 32-edge upper bounds, using the largest degrees and the
deficit from five units per edge. -/

@[expose] public section
namespace KiwiLean.Wave45_5

open Finset
open scoped Sym2

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The degree profile excluded by Schmeichel and Hakimi for simple planar graphs. -/
def EndpointForbiddenProfile : Prop :=
  Fintype.card V = 13 ∧ ∃ x : V, G.degree x = 4 ∧ ∀ y, y ≠ x → G.degree y = 5

private def loss (e : Sym2 V) : ℕ := 5-edgeWeight G e

private def bonus (e : Sym2 V) : ℕ := edgeWeight G e-5

omit [DecidableEq V] in
private theorem specialty_balance :
    specialty G + (∑ e ∈ G.edgeFinset, loss G e) =
      5*G.edgeFinset.card + ∑ e ∈ G.edgeFinset, bonus G e := by
  unfold specialty
  have he (e : Sym2 V) : edgeWeight G e + loss G e = 5+bonus G e := by
    unfold loss bonus
    omega
  rw [← sum_add_distrib]
  calc
    _ = ∑ e ∈ G.edgeFinset, (5 + bonus G e) := sum_congr rfl (fun e _ => he e)
    _ = _ := by
      rw [sum_add_distrib, sum_const_nat (f:=fun _ : Sym2 V => 5) (fun _ _ => rfl), Nat.mul_comm]

private theorem mem_incidence_iff {e : Sym2 V} {x : V} :
    e ∈ G.incidenceFinset x ↔ e ∈ G.edgeFinset ∧ x ∈ e := by
  rw [G.incidenceFinset_eq_filter, mem_filter]

private theorem weight_le_degree {e : Sym2 V} {x : V} (he : e ∈ G.incidenceFinset x) :
    edgeWeight G e ≤ G.degree x := by
  have hx := ((mem_incidence_iff G).mp he).2
  induction e using Sym2.inductionOn with
  | hf a b =>
    rw [edgeWeight_mk]
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _

private theorem incidence_loss_lower {x : V} {I : Finset (Sym2 V)} (hI : I ⊆ G.incidenceFinset x) :
    I.card*(5-G.degree x) ≤ ∑ e ∈ I, loss G e := by
  calc
    _ = ∑ _e ∈ I, (5-G.degree x) := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ _ := sum_le_sum (fun e he => Nat.sub_le_sub_left (weight_le_degree G (hI he)) _)

private theorem low_loss {x : V} :
    G.degree x*(5-G.degree x) ≤ ∑ e ∈ G.edgeFinset, loss G e := by
  have h := incidence_loss_lower G (x:=x) (I:=G.incidenceFinset x) (Subset.rfl)
  rw [G.card_incidenceFinset_eq_degree] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (G.incidenceFinset_subset x) (fun _ _ _ => Nat.zero_le _))

private theorem adjacent_degree_one_excludes_large {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x=1) (hy : G.degree y=1) (hconn : G.Connected) :
    Fintype.card V ≤ 2 := by
  have ux (z : V) (hz : G.Adj x z) : z=y := by
    obtain ⟨w,_,hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx
    exact (hw z hz).trans (hw y hxy).symm
  have uy (z : V) (hz : G.Adj y z) : z=x := by
    obtain ⟨w,_,hw⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hy
    exact (hw z hz).trans (hw x hxy.symm).symm
  have hall (z : V) : z=x ∨ z=y := by
    have hz := (G.reachable_iff_reflTransGen x z).mp (hconn x z)
    induction hz with
    | refl => exact Or.inl rfl
    | tail _ hab ih =>
      rcases ih with rfl | rfl
      · exact Or.inr (ux _ hab)
      · exact Or.inl (uy _ hab)
  have hs : (univ : Finset V) ⊆ {x,y} :=
    fun z _ => by simpa only [mem_insert, mem_singleton] using hall z
  have hc := card_le_card hs
  simpa only [card_univ, card_pair hxy.ne] using hc

private theorem intersection_incidence_card {x y : V} (hne : x ≠ y) :
    (G.incidenceFinset y ∩ G.incidenceFinset x).card = if G.Adj x y then 1 else 0 := by
  have hsame {e : Sym2 V} (h : e ∈ G.incidenceFinset y ∩ G.incidenceFinset x) :
      e = s(x,y) := by
    rcases mem_inter.mp h with ⟨hy,hx⟩
    exact (Sym2.mem_and_mem_iff hne).mp ⟨((mem_incidence_iff G).mp hx).2,
      ((mem_incidence_iff G).mp hy).2⟩
  by_cases hxy : G.Adj x y
  · rw [ite_eq_left hxy]
    have hs : G.incidenceFinset y ∩ G.incidenceFinset x = {s(x,y)} := by
      ext e
      constructor
      · intro he
        exact mem_singleton.mpr (hsame he)
      · intro he
        obtain rfl := mem_singleton.mp he
        have hE : s(x,y) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hxy
        exact mem_inter.mpr ⟨(mem_incidence_iff G).mpr ⟨hE,Sym2.mem_mk_right _ _⟩,
          (mem_incidence_iff G).mpr ⟨hE,Sym2.mem_mk_left _ _⟩⟩
    rw [hs,card_singleton]
  · rw [ite_eq_right hxy]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have hE := G.incidenceFinset_subset x (mem_inter.mp he).2
    rw [hsame he] at hE
    exact hxy (SimpleGraph.mem_edgeFinset.mp hE)

private theorem two_low_loss_ordered {x y : V} (hne : x ≠ y)
    (hpos : 0 < G.degree x) (hxy : G.degree x ≤ G.degree y) (hy : G.degree y ≤ 4)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) :
    7 ≤ ∑ e ∈ G.edgeFinset, loss G e := by
  let I := G.incidenceFinset x
  let J := G.incidenceFinset y \ I
  have hs : I ∪ J ⊆ G.edgeFinset := union_subset
    (G.incidenceFinset_subset x) (sdiff_subset.trans (G.incidenceFinset_subset y))
  have hd : Disjoint I J := disjoint_sdiff
  have hI : I.card=G.degree x := G.card_incidenceFinset_eq_degree x
  have hJ : J.card + (if G.Adj x y then 1 else 0) = G.degree y := by
    rw [← intersection_incidence_card G hne]
    exact (card_sdiff_add_card_inter _ _).trans (G.card_incidenceFinset_eq_degree y)
  have h1 := incidence_loss_lower G (x:=x) (I:=I) Subset.rfl
  have h2 := incidence_loss_lower G (x:=y) (I:=J) sdiff_subset
  have hcalc : 7 ≤ I.card*(5-G.degree x)+J.card*(5-G.degree y) := by
    have hDx := hxy.trans hy
    have hpy := hpos.trans_le hxy
    by_cases ha : G.Adj x y
    · have hp : 2 ≤ G.degree y := by
        by_contra hb
        have hh : Fintype.card V≤2 := adjacent_degree_one_excludes_large G ha (by omega) (by omega) hconn
        omega
      simp only [ite_eq_left ha] at hJ
      generalize hdx : G.degree x = a at *
      generalize hdy : G.degree y = b at *
      interval_cases a <;> interval_cases b <;> omega
    · simp only [ite_eq_right ha, add_zero] at hJ
      generalize hdx : G.degree x = a at *
      generalize hdy : G.degree y = b at *
      interval_cases a <;> interval_cases b <;> omega
  calc
    7 ≤ _ := hcalc
    _ ≤ (∑ e ∈ I, loss G e)+(∑ e ∈ J, loss G e) := Nat.add_le_add h1 h2
    _ = ∑ e ∈ I ∪ J, loss G e := (sum_union hd).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

private theorem two_low_loss {x y : V} (hne : x ≠ y) (hx : G.degree x ≤ 4) (hy : G.degree y ≤ 4)
    (hconn : G.Connected) (hn : 3 ≤ Fintype.card V) (hpos : ∀ v, 0 < G.degree v) :
    7 ≤ ∑ e ∈ G.edgeFinset, loss G e := by
  rcases le_total (G.degree x) (G.degree y) with h | h
  · exact two_low_loss_ordered G hne (hpos x) h hy hconn hn
  · exact two_low_loss_ordered G hne.symm (hpos y) h hx hconn hn

private theorem exists_topThree (hn : 3 ≤ Fintype.card V) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.degree b ≤ G.degree a ∧ G.degree c ≤ G.degree b ∧
      ∀ v, v ≠ a → v ≠ b → v ≠ c → G.degree v ≤ G.degree c := by
  have hA : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ]; omega)
  obtain ⟨a,ha,ha_max⟩ := exists_max_image univ (fun v => G.degree v) hA
  let B := (univ : Finset V).erase a
  have hB_card : B.card = Fintype.card V-1 := by
    dsimp only [B]
    rw [card_erase_of_mem ha,card_univ]
  have hB : B.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,hb,hb_max⟩ := exists_max_image B (fun v => G.degree v) hB
  let C := B.erase b
  have hC_card : C.card = Fintype.card V-2 := by
    dsimp only [C]
    rw [card_erase_of_mem hb,hB_card]
    omega
  have hC : C.Nonempty := card_pos.mp (by omega)
  obtain ⟨c,hc,hc_max⟩ := exists_max_image C (fun v => G.degree v) hC
  refine ⟨a,b,c,(mem_erase.mp hb).1.symm,(mem_erase.mp (mem_erase.mp hc).2).1.symm,
    (mem_erase.mp hc).1.symm,ha_max b (mem_univ _),hb_max c (mem_erase.mp hc).2,?_⟩
  intro v hva hvb _
  exact hc_max v (mem_erase.mpr ⟨hvb,mem_erase.mpr ⟨hva,mem_univ _⟩⟩)

private theorem total_bonus_bound {a b c : V} (habDeg : G.degree b ≤ G.degree a)
    (hcDeg : G.degree c ≤ 5)
    (htop : ∀ v, v ≠ a → v ≠ b → v ≠ c → G.degree v ≤ G.degree c) :
    (∑ e ∈ G.edgeFinset, bonus G e) ≤ G.degree b-5 := by
  have hhigh (v : V) (hv : 6 ≤ G.degree v) : v=a ∨ v=b := by
    by_contra h
    have hne : v ≠ a ∧ v ≠ b := not_or.mp h
    by_cases hvc : v=c
    · subst v
      omega
    · exact (by omega : ¬ G.degree v ≤ G.degree c) (htop v hne.1 hne.2 hvc)
  have hp (e : Sym2 V) (he : e ∈ G.edgeFinset) : 6 ≤ edgeWeight G e → e=s(a,b) := by
    induction e using Sym2.inductionOn with
    | hf x y =>
      intro hw
      rw [edgeWeight_mk,le_min_iff] at hw
      have ha : G.Adj x y := SimpleGraph.mem_edgeFinset.mp he
      rcases hhigh x hw.1 with rfl | rfl <;> rcases hhigh y hw.2 with rfl | rfl
      · exact (ha.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (ha.ne rfl).elim
  calc
    _ ≤ ∑ e ∈ G.edgeFinset, if e=s(a,b) then G.degree b-5 else 0 := by
      apply sum_le_sum
      intro e he
      by_cases hw : 6 ≤ edgeWeight G e
      · obtain rfl := hp e he hw
        simp [bonus, min_eq_right habDeg]
      · have hz : bonus G e=0 := by unfold bonus; omega
        rw [hz]
        exact Nat.zero_le _
    _ ≤ _ := by
      rw [sum_ite_eq']
      split_ifs <;> omega

private def otherExcess (x : V) : ℕ := ∑ v ∈ (univ.erase x), (G.degree v-5)

private theorem sum_degrees_single_low {x : V} (hothers : ∀ v, v ≠ x → 5 ≤ G.degree v) :
    2*G.edgeFinset.card = 5*(Fintype.card V-1)+G.degree x+otherExcess G x := by
  have h := sum_erase_add (s:=(univ : Finset V)) (fun v => G.degree v) (mem_univ x)
  rw [G.sum_degrees_eq_twice_card_edges] at h
  rw [← h]
  have hsum : (∑ v ∈ univ.erase x, G.degree v) =
      ∑ v ∈ univ.erase x, (5+(G.degree v-5)) :=
    sum_congr rfl (fun v hv => by have := hothers v (mem_erase.mp hv).1; omega)
  rw [hsum,sum_add_distrib,
    sum_const_nat (f:=fun _ : V => 5) (fun _ _ => rfl),card_erase_of_mem (mem_univ x),card_univ,
    otherExcess]
  omega

private theorem otherExcess_le_two {x a b c : V}
    (hothers : ∀ v, v ≠ x → 5 ≤ G.degree v) (hn : 13 ≤ Fintype.card V)
    (habDeg : G.degree b ≤ G.degree a) (hbcDeg : G.degree c ≤ G.degree b)
    (htop : ∀ v, v ≠ a → v ≠ b → v ≠ c → G.degree v ≤ G.degree c)
    (hC : 3*G.degree a+2*G.degree b+G.degree c ≤ 35) :
    otherExcess G x ≤ 2 := by
  have hthird : 5 ≤ G.degree c := by
    by_contra h
    have hsub : (univ : Finset V) ⊆ {a,b,x} := by
      intro v _
      simp only [mem_insert,mem_singleton]
      by_contra hn'
      push Not at hn'
      obtain ⟨hav,hbv,hxv⟩ := hn'
      have hd := hothers v hxv
      by_cases hvc : v=c
      · subst v
        omega
      · have := htop v hav hbv hvc
        omega
    have hle := card_le_card hsub
    rw [card_univ] at hle
    have h3 : ({a,b,x} : Finset V).card ≤ 3 :=
      (card_insert_le _ _).trans (by
        have hpair := card_insert_le b ({x} : Finset V)
        simp only [card_singleton] at hpair
        omega)
    omega
  have ha : G.degree a-5 + (G.degree b-5) ≤ 2 := by omega
  have hb (v : V) (hv : v ∈ univ.erase x) :
      G.degree v-5 ≤ (if v=a then G.degree a-5 else 0) + (if v=b then G.degree b-5 else 0) := by
    have hvx := (mem_erase.mp hv).1
    split_ifs with hva hvb hvb
    · subst v
      omega
    · subst v
      omega
    · subst v
      omega
    · have hvc : G.degree v ≤ 5 := by
        by_cases hv' : v=c
        · subst v
          omega
        · have := htop v hva hvb hv'
          omega
      omega
  unfold otherExcess
  refine (sum_le_sum hb).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
  split_ifs <;> omega

private theorem degree_second_small_of_excess {x a b : V} (hab : a ≠ b)
    (habDeg : G.degree b ≤ G.degree a) (hx : G.degree x ≤ 4)
    (Hexcess : otherExcess G x ≤ 1) : G.degree b ≤ 5 := by
  by_contra h
  have hax : a ≠ x := fun he => by rw [he] at habDeg; omega
  have hbx : b ≠ x := fun he => by rw [he] at h; omega
  have hsub : ({a,b} : Finset V) ⊆ univ.erase x := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_erase.mpr ⟨hax,mem_univ _⟩
    · exact mem_erase.mpr ⟨hbx,mem_univ _⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f:=fun v => G.degree v-5) hsub (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hab] at hle
  change (G.degree a-5)+(G.degree b-5) ≤ otherExcess G x at hle
  omega

private theorem endpoint_order (hEuler : EulerCap G) (hm : 31 ≤ G.edgeFinset.card) :
    13 ≤ Fintype.card V := by
  have hh := minimum_order_le_card G hEuler (by omega)
  omega

/-- The two endpoint bounds follow from Euler's induced-subgraph edge cap,
connectedness, and the independently supplied exclusion of the one forbidden
degree profile at 32 edges. -/
theorem endpoint_upper (hEuler : EulerCap G) (hconn : G.Connected)
    (hm : G.edgeFinset.card = 31 ∨ G.edgeFinset.card = 32)
    (hForbidden : G.edgeFinset.card = 32 → ¬ EndpointForbiddenProfile G) :
    specialty G ≤ answer G.edgeFinset.card := by
  have hn := endpoint_order G hEuler (by omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hpos (x : V) : 0 < G.degree x := hconn.preconnected.degree_pos_of_nontrivial x
  have hlayer1 : layerVertices G 1 = univ := by
    ext z
    simp [layerVertices, Nat.succ_le_of_lt (hpos z)]
  obtain ⟨a,b,c,hab,hac,hbc,habDeg,hbcDeg,htop⟩ := exists_topThree G (by omega)
  have hEulerUpper := specialty_plus_topThree_add_one_le G (layerEuler_of_eulerCap G hEuler)
    (by omega) (by rw [hlayer1,card_univ]; exact hn) hab hac hbc habDeg hbcDeg htop
  have htarget : answer G.edgeFinset.card = if G.edgeFinset.card=31 then 151 else 155 := by
    rcases hm with hm' | hm' <;> rw [hm'] <;> rfl
  rw [htarget]
  by_cases hC : 36 ≤ 3*G.degree a+2*G.degree b+G.degree c
  · split_ifs <;> omega
  have hb : G.degree b ≤ 6 := by have := hpos c; omega
  have hc : G.degree c ≤ 5 := by omega
  have hB := total_bonus_bound G habDeg hc htop
  have hbalance := specialty_balance G
  by_cases htwo : ∃ x y : V, x ≠ y ∧ G.degree x ≤ 4 ∧ G.degree y ≤ 4
  · obtain ⟨x,y,hne,hx,hy⟩ := htwo
    have hLoss := two_low_loss G hne hx hy hconn (by omega) hpos
    split_ifs <;> omega
  have hone : ∃ x : V, G.degree x ≤ 4 := by
    by_contra h
    push Not at h
    have hS : 5*Fintype.card V ≤ 2*G.edgeFinset.card := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        _ = ∑ _v : V, (5:ℕ) := by
          rw [sum_const_nat (f:=fun _ : V => 5) (fun _ _ => rfl),card_univ,Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun v _ => by have := h v; omega)
    omega
  obtain ⟨x,hx⟩ := hone
  have hothers (v : V) (hv : v≠x) : 5 ≤ G.degree v := by
    by_contra! h
    exact htwo ⟨v,x,hv,by omega,hx⟩
  have hTotal := sum_degrees_single_low G hothers
  have hn' : Fintype.card V=13 := by have := hpos x; omega
  have hLoss := low_loss G (x:=x)
  by_cases hm31 : G.edgeFinset.card = 31
  · rw [ite_eq_left hm31]
    have hcases : G.degree x=1 ∨ G.degree x=2 := by have := hpos x; omega
    rcases hcases with hdx | hdx
    · have hExcess : otherExcess G x ≤ 1 := by omega
      have h5 := degree_second_small_of_excess G hab habDeg hx hExcess
      rw [hdx] at hLoss
      omega
    · rw [hdx] at hLoss
      omega
  · rw [ite_eq_right hm31]
    have hm32 : G.edgeFinset.card=32 := by omega
    have hExcess := otherExcess_le_two G hothers hn habDeg hbcDeg htop (by omega)
    have hcases : G.degree x=2 ∨ G.degree x=3 ∨ G.degree x=4 := by omega
    rcases hcases with hdx | hdx | hdx
    · rw [hdx] at hLoss
      omega
    · rw [hdx] at hLoss
      omega
    · exfalso
      apply hForbidden hm32
      refine ⟨hn',x,hdx,?_⟩
      intro v hv
      have hsingle : G.degree v-5 ≤ otherExcess G x :=
        single_le_sum (fun y _ => Nat.zero_le (G.degree y-5)) (mem_erase.mpr ⟨hv,mem_univ _⟩)
      have h := hothers v hv
      omega

theorem endpoint31_upper (hEuler : EulerCap G) (hconn : G.Connected)
    (hm : G.edgeFinset.card = 31) : specialty G ≤ 151 := by
  have h := endpoint_upper G hEuler hconn (Or.inl hm) (fun h => by omega)
  rwa [hm] at h

theorem endpoint32_upper (hEuler : EulerCap G) (hconn : G.Connected)
    (hm : G.edgeFinset.card = 32) (hForbidden : ¬ EndpointForbiddenProfile G) :
    specialty G ≤ 155 := by
  have h := endpoint_upper G hEuler hconn (Or.inr hm) (fun _ => hForbidden)
  rwa [hm] at h

#print axioms endpoint31_upper
#print axioms endpoint32_upper

end KiwiLean.Wave45_5
