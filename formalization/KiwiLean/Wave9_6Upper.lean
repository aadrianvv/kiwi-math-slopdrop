module

public import KiwiLean.Wave9_6Interface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

public section
namespace KiwiLean.Wave9_6
open Finset

/-- Losses from the missing matching vertices, cluster rounding, and unused
ends of long-path pools each cost at most a 1/H fraction. -/
private theorem capacity_bound (H N n r m t k cap : ℕ) (hH : 20 ≤ H)
    (hN : ((3:ℝ)/2+10/(H:ℝ))*n ≤ N) (hsmall : (N:ℝ) ≤ 3*n)
    (hmass : (1-1/(H:ℝ))*N ≤ (r:ℝ)*m)
    (hcover : (1-1/(H:ℝ))*r ≤ 3*(t:ℝ))
    (hcap : (1-1/(H:ℝ))*m ≤ cap) : n ≤ k+2*t*cap := by
  let a := 1-1/(H:ℝ)
  have hp : 0 < (H:ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH' : (20:ℝ) ≤ H := by exact_mod_cast hH
  have inv : 0 ≤ 1/(H:ℝ) := by positivity
  have hi : 1/(H:ℝ) ≤ 1 := (div_le_one hp).mpr (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have product := mul_le_mul hcover hcap (mul_nonneg ha (Nat.cast_nonneg _)) (by positivity)
  have mass := mul_le_mul_of_nonneg_left hmass (sq_nonneg a)
  have three : 1-3/(H:ℝ) ≤ a^3 := by
    dsimp [a]
    have hsq := mul_nonneg (sq_nonneg (1/(H:ℝ))) (show 0 ≤ 3-1/(H:ℝ) by linarith)
    simp only [div_eq_mul_inv,one_mul] at hsq ⊢
    nlinarith only [hsq]
  have loss := mul_le_mul_of_nonneg_right three (Nat.cast_nonneg N)
  have small := mul_le_mul_of_nonneg_left hsmall inv
  change (a*(r:ℝ))*(a*m) ≤ _ at product
  change a^2*(a*N) ≤ _ at mass
  have final : (n:ℝ) ≤ 2*t*cap := by
    have nz := mul_nonneg inv (Nat.cast_nonneg (α := ℝ) n)
    simp only [div_eq_mul_inv,one_mul] at loss small hN nz
    nlinarith only [product,mass,loss,small,hN,nz]
  have : n ≤ 2*t*cap := by exact_mod_cast final
  omega

private theorem missing_parts {V : Type*} [Fintype V] [DecidableEq V]
    (P : Finpartition (univ : Finset V)) (red : Finset V → Finset V → Option (Fin 3)) :
    (univ.offDiag.filter fun x : P.parts × P.parts => red x.1 x.2 = none).card ≤
      (P.parts.offDiag.filter fun x => red x.1 x.2 = none).card := by
  apply card_le_card_of_injOn (fun x : P.parts × P.parts => (x.1.val,x.2.val))
  · intro x hx
    obtain ⟨hf,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨x.1.property,x.2.property,
      fun h => (mem_offDiag.mp hf).2.2 (Subtype.ext h)⟩,he⟩
  · intro x _ y _ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))


private theorem numerics {H k m : ℕ} (hH : 20 ≤ H) (hm : 1000*H*(k+20) ≤ m)
    {q : ℚ} (_hq : 0 < q) (hq' : q ≤ 1/(4000*(H:ℚ))) :
    let e := m/(1000*H)
    64*(k+2*e+1)+2*e ≤ m ∧ (m:ℚ)*(2*q) ≤ e+1 ∧
      (1-1/(H:ℝ))*m ≤ (m-(k+9*e+9):ℕ) := by
  let e := m/(1000*H)
  change 64*(k+2*e+1)+2*e ≤ m ∧ (m:ℚ)*(2*q) ≤ e+1 ∧ _
  have Hpos : 0 < H := by omega
  have ed : e*(1000*H) ≤ m := Nat.div_mul_le_self .. 
  have lower : 1000*H ≤ 1000*H*(k+20) := Nat.le_mul_of_pos_right _ (by omega)
  have hk : 1000*(k+20) ≤ m :=
    ((Nat.mul_le_mul_right _ (show 1000 ≤ 1000*H by nlinarith)).trans hm)
  have he : 1000*e ≤ m := by nlinarith [Nat.mul_le_mul_left e (show 1000 ≤ 1000*H by nlinarith)]
  have hcost : H*(k+9*e+9) ≤ m := by nlinarith
  have cost : k+9*e+9 ≤ m := (Nat.le_mul_of_pos_left _ Hpos).trans hcost
  refine ⟨by omega,?_,?_⟩
  · have hq₂ : 2*q ≤ 1/(1000*(H:ℚ)) := by
      have hp : 0 < (H:ℚ) := by exact_mod_cast Hpos
      have h := (le_div_iff₀ (by positivity)).mp hq'
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    have hd := Nat.lt_mul_div_succ m (show 0 < 1000*H by omega)
    have hcast : (m:ℚ) < 1000*(H:ℚ)*((e:ℚ)+1) := by exact_mod_cast hd
    refine (mul_le_mul_of_nonneg_left hq₂ (Nat.cast_nonneg _)).trans ?_
    have hp : 0 < (1000:ℚ)*H := by positivity
    rw [mul_one_div,div_le_iff₀ hp]; linarith
  · rw [Nat.cast_sub cost]
    push_cast
    have hp : (0:ℝ) < H := by exact_mod_cast Hpos
    have hcost' : (H:ℝ)*(k+9*(e:ℝ)+9) ≤ m := by exact_mod_cast hcost
    have hdiv : (k:ℝ)+9*e+9 ≤ (m:ℝ)/H := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hcost')
    change (1-1/(H:ℝ))*m ≤ (m:ℝ)-((k:ℝ)+9*e+9)
    rw [sub_mul,one_mul,one_div_mul_eq_div]
    linarith

set_option maxHeartbeats 1000000 in
/-- A marked-walk theorem for almost-complete reduced colourings suffices for
the sharp upper asymptotic, including an actual cycle of the requested odd order. -/
theorem odd_cycle_upper_of_reduced (reduced : ReducedWalkTheorem) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n%2 = 1 →
      ∃ N : ℕ, (N:ℝ) ≤ (3/2+ξ)*n ∧
        ∀ (col : Fin N → Fin N → Fin 3), (∀ x y, col x y = col y x) →
          HasFewChangeCycle col n := by
  classical
  obtain ⟨h,hh⟩ := exists_nat_gt (20/ξ)
  let H := max 20 h
  have hH : 20 ≤ H := le_max_left .. 
  have hHp : 0 < H := by omega
  have hp : (0:ℝ)<H := by exact_mod_cast hHp
  have hξH : 20/(H:ℝ) ≤ ξ := by
    have hh' := (div_lt_iff₀ hξ).mp hh
    have hd : (h:ℝ) ≤ H := by exact_mod_cast le_max_right 20 h
    apply (div_le_iff₀ hp).mpr
    nlinarith [mul_le_mul_of_nonneg_right hd hξ.le]
  obtain ⟨δ,l,B,hδ,walk⟩ := reduced H hHp
  obtain ⟨q,hq,hq'⟩ := exists_pos_rat_lt (show (0:ℝ) < min (δ/3) (1/(4000*(H:ℝ))) by positivity)
  have qδ := lt_of_lt_of_le hq' (min_le_left ..)
  have qH := lt_of_lt_of_le hq' (min_le_right ..)
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have qsmall : (q:ℝ) ≤ 1/1000 := by
    have hh := (lt_div_iff₀ (by positivity)).mp qH
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    nlinarith [mul_nonneg qpos.le (sub_nonneg.mpr h1)]
  obtain ⟨R,N₀,reg⟩ := equal_cluster_reduction qpos (by linarith) l 1
  let K := (range (R+1)).sup B
  let L := 1000*H*(K+20)
  refine ⟨max (max N₀ H) ((R+1)*(L+1)),?_⟩
  intro n hn odd
  let N := ⌊((3:ℝ)/2+20/(H:ℝ))*n⌋₊
  have hnH : H ≤ n := (le_max_right ..).trans ((le_max_left ..).trans hn)
  have npos : 0 < n := hHp.trans_le hnH
  have hn' : (H:ℝ) ≤ n := by exact_mod_cast hnH
  have nH : 1 ≤ (n:ℝ)/H := (one_le_div hp).mpr hn'
  have hN : ((3:ℝ)/2+10/(H:ℝ))*n ≤ N := by
    have hf := Nat.lt_floor_add_one (((3:ℝ)/2+20/(H:ℝ))*n)
    change _ < (N:ℝ)+1 at hf
    simp only [div_eq_mul_inv] at nH hf ⊢
    linarith
  have nN : n ≤ N := by exact_mod_cast (show (n:ℝ) ≤ N by
    linarith [mul_nonneg (show (0:ℝ) ≤ 10/H by positivity) (Nat.cast_nonneg (α := ℝ) n)])
  have Ntop := Nat.floor_le (show 0 ≤ ((3:ℝ)/2+20/(H:ℝ))*n by positivity)
  change (N:ℝ) ≤ _ at Ntop
  refine ⟨N,Ntop.trans (mul_le_mul_of_nonneg_right (by linarith only [hξH]) (Nat.cast_nonneg _)),?_⟩
  intro col sym
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (npos.trans_le nN)
  obtain ⟨P,m,A,red,hl,hR,hm,hs,rem,sy,di,miss,pairs⟩ := reg (Fin N) col sym (by
    simp only [Fintype.card_fin]; exact (le_max_left ..).trans ((le_max_left ..).trans (hn.trans nN)))
  let r := P.parts.card
  have rem' : N-r*m < r := by simpa only [Fintype.card_fin] using rem
  have size : L ≤ m := by
    by_contra! h
    have bad := Nat.mul_le_mul hR (show m+1 ≤ L by omega)
    have low : (R+1)*(L+1) ≤ N := (le_max_right ..).trans (hn.trans nN)
    change r ≤ R at hR
    change r*(m+1) ≤ R*L at bad
    nlinarith [show N < r*m+r by omega]
  let red' := fun i j : P.parts => red i.val j.val
  obtain ⟨k,hk,W,hw⟩ := walk P.parts red' (fun i j => sy _ _) (fun i => di _)
    (by simpa using hl) (by
      have a := missing_parts P red
      change _ ≤ δ*(Fintype.card P.parts : ℝ)^2
      rw [Fintype.card_coe]
      refine (show (_ : ℝ) ≤ _ by exact_mod_cast a).trans (miss.trans ?_)
      have u : ((P.parts.card*(P.parts.card-1):ℕ):ℝ) ≤ (r:ℝ)^2 := by
        rw [sq]; exact_mod_cast Nat.mul_le_mul_left r (Nat.sub_le ..)
      nlinarith [mul_le_mul_of_nonneg_right u qpos.le,
        mul_le_mul_of_nonneg_right (show 3*(q:ℝ) ≤ δ by linarith) (sq_nonneg (r:ℝ))])
  simp only [Fintype.card_coe] at hk hw
  have hkK : k ≤ K := hk.trans (le_sup (f := B) (mem_range.mpr (by omega : r < R+1)))
  have hmk : 1000*H*(k+20) ≤ m := (Nat.mul_le_mul_left _ (Nat.add_le_add_right hkK 20)).trans size
  let e := m/(1000*H)
  have qq : q ≤ 1/(4000*(H:ℚ)) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact qH.le
  obtain ⟨sizes,eb,cap⟩ := numerics hH hmk hq qq
  have hdj (i j : P.parts) (hne : i ≠ j) : Disjoint (A i) (A j) :=
    (P.disjoint i.property j.property (fun h => hne (Subtype.ext h))).mono
      (hs _ i.property).1 (hs _ j.property).1
  apply cycle_from_cluster_witness col sym (fun i : P.parts => A i) hdj red' (fun i => di _) W
    (2*q) (fun i => (hs _ i.property).2) sizes eb (by exact_mod_cast (show 2*(q:ℝ) ≤ 1 by linarith))
  · intro i j c h
    obtain ⟨hu,hd⟩ := pairs _ i.property _ j.property c h
    refine ⟨by simpa only [Rat.cast_mul,Rat.cast_ofNat] using hu,?_⟩
    have gap : (1:ℝ)/8 ≤ ((colourLayer col sym c).edgeDensity (A i) (A j):ℝ)-2*(q:ℝ) := by linarith
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact gap
  · have low : (R+1)*(L+1) ≤ n := (le_max_right ..).trans hn
    have KL : K ≤ L := by dsimp [L]; nlinarith
    exact hkK.trans (by nlinarith)
  · apply capacity_bound H N n r m W.marks.card k _ hH hN _ _ _ cap
    · have h20 : 20/(H:ℝ) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hH)
      have a := mul_le_mul_of_nonneg_right h20 (Nat.cast_nonneg (α := ℝ) n)
      linarith
    · have mh : H ≤ m := by nlinarith
      have nr : N < r*(m+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have rH : r*H ≤ r*m := Nat.mul_le_mul_left r mh
      by_cases big : r*m ≤ N
      · have hh : (r:ℝ) ≤ (N:ℝ)/H := (le_div_iff₀ hp).mpr (by exact_mod_cast rH.trans big)
        have nn : (N:ℝ) ≤ r*m+r := by exact_mod_cast (show N ≤ r*m+r by omega)
        rw [sub_mul,one_mul,one_div_mul_eq_div]; linarith
      · have nn : (N:ℝ) ≤ r*m := by exact_mod_cast (by omega : N ≤ r*m)
        rw [sub_mul,one_mul]; linarith [mul_nonneg (show (0:ℝ) ≤ 1/H by positivity) (Nat.cast_nonneg (α := ℝ) N)]
    · have x : (r:ℝ) ≤ 3*(W.marks.card:ℝ) + ((r/H:ℕ):ℝ) := by exact_mod_cast hw
      have y := Nat.cast_div_le (α := ℝ) (m := r) (n := H)
      rw [sub_mul,one_mul,one_div_mul_eq_div]; linarith
  · exact odd

#print axioms odd_cycle_upper_of_reduced
end KiwiLean.Wave9_6
