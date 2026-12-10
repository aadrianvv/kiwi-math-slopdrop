module

public import KiwiLean.Wave16_2Bulk
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! The two parity cycles created by the difference of the shifted intervals. -/

@[expose] public section
namespace KiwiLean.Wave16_2

open Equiv Equiv.Perm

/-- Cyclic step two on the indicated interval, fixing all other positions. -/
def intervalShiftTwo (o s x : ℕ) : ℕ :=
  if o ≤ x ∧ x < o+s then o+(x-o+2)%s else x

private theorem intervalShiftTwo_val {o L x : ℕ} (_hL : 1 ≤ L) :
    intervalShiftTwo o (2*L) x =
      if o ≤ x ∧ x < o+2*L then
        if x+2 < o+2*L then x+2 else x+2-2*L
      else x := by
  unfold intervalShiftTwo
  split_ifs with h h'
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : 2*L ≤ x-o+2), Nat.mod_eq_of_lt (by omega)]
    omega
  · rfl

private theorem prefixShiftTwo_inv {n L : ℕ} (hL : 1 ≤ L) (U : Perm (Fin n))
    (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val) (x : Fin n) :
    ((U⁻¹) x).val =
      if x.val < 2*L then
        if x.val < 2 then x.val+2*L-2 else x.val-2
      else x.val := by
  have h := hU (U⁻¹ x)
  rw [show U (U⁻¹ x) = x from U.apply_symm_apply x, intervalShiftTwo_val hL] at h
  simp only [Nat.zero_le, true_and, zero_add] at h
  split_ifs at h ⊢ <;> omega

/-- The relative motion in a single parity track. -/
private def trackMove (L d x : ℕ) : ℕ :=
  if x = 0 then L else
    if x ≤ d then x-1 else
      if L ≤ x ∧ x < L+d then
        if x+1 = L+d then d else x+1
      else x

private theorem intervalDifference_on_track {n L h d r q : ℕ}
    (hd : 1 ≤ d) (hdL : d < L) (hr : r < 2)
    (hstart : h ≤ 2*d+r) (hprev : 2*d+r < h+2)
    (U V : Perm (Fin n))
    (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val)
    (hV : ∀ x, (V x).val = intervalShiftTwo h (2*L) x.val)
    (x : Fin n) (hx : x.val = 2*q+r) :
    ((V*U⁻¹) x).val = 2*trackMove L d q+r := by
  rw [mul_apply, hV, intervalShiftTwo_val (by omega : 1 ≤ L),
    prefixShiftTwo_inv (by omega : 1 ≤ L) U hU, hx, trackMove]
  split_ifs <;> omega

/-- The cyclic order `0,L,...,L+d-1,d,...,1` of the moved track entries. -/
private def trackIndex (L d : ℕ) (i : Fin (2*d+1)) : ℕ :=
  if i.val = 0 then 0 else if i.val ≤ d then L+(i.val-1) else 2*d+1-i.val

private theorem trackIndex_injective {L d : ℕ} (hdL : d < L) :
    Function.Injective (trackIndex L d) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  unfold trackIndex at h
  split_ifs at h <;> omega

private theorem trackIndex_lt {L d : ℕ} (hdL : d < L) (hd : 0 < d) (i : Fin (2*d+1)) :
    trackIndex L d i < L+d := by
  have hi := i.isLt
  unfold trackIndex
  split_ifs <;> omega

private theorem trackIndex_cases {L d x : ℕ} (_hL : d < L)
    (hx : x ≤ d ∨ (L ≤ x ∧ x < L+d)) :
    ∃ i : Fin (2*d+1), trackIndex L d i = x := by
  rcases hx with h | ⟨h₁,h₂⟩
  · by_cases h0 : x = 0
    · exact ⟨⟨0, by omega⟩, by simp [trackIndex, h0]⟩
    · refine ⟨⟨2*d+1-x, by omega⟩, ?_⟩
      have hn : ¬ 2*d+1-x ≤ d := by omega
      have hp : 2*d+1-x ≠ 0 := by omega
      simp [trackIndex, hp, hn]
      omega
  · refine ⟨⟨x-L+1, by omega⟩, ?_⟩
    have hd : x-L+1 ≤ d := by omega
    simp [trackIndex, hd]
    omega

private theorem trackMove_of_outside {L d x : ℕ}
    (h : ¬ (x ≤ d ∨ (L ≤ x ∧ x < L+d))) : trackMove L d x = x := by
  unfold trackMove
  split_ifs <;> omega

private theorem trackIndex_rotate {L d : ℕ} (hd : 1 ≤ d) (hdL : d < L)
    (i : Fin (2*d+1)) :
    trackMove L d (trackIndex L d i) = trackIndex L d (finRotate (2*d+1) i) := by
  have hi := i.isLt
  have hrot : (finRotate (2*d+1) i).val =
      if i.val = 2*d then 0 else i.val+1 := by
    rw [coe_finRotate]
    simp [Fin.ext_iff]
  simp only [trackIndex, hrot, trackMove]
  split_ifs <;> first | contradiction | omega

private def trackEmbedding {n L d r : ℕ} (hd : 0 < d) (hdL : d < L)
    (hfit : 2*(L+d-1)+r < n) : Fin (2*d+1) ↪ Fin n where
  toFun i := ⟨2*trackIndex L d i+r, by
    have := trackIndex_lt hdL hd i
    omega⟩
  inj' := by
    intro i j h
    apply trackIndex_injective hdL
    have hq := congrArg Fin.val h
    change 2*trackIndex L d i+r = 2*trackIndex L d j+r at hq
    omega

private theorem trackEmbedding_apply {n L d r : ℕ} (hd : 0 < d) (hdL : d < L)
    (hfit : 2*(L+d-1)+r < n) (i : Fin (2*d+1)) :
    (trackEmbedding hd hdL hfit i).val = 2*trackIndex L d i+r := rfl

private theorem track_commute {n L h d r : ℕ} (hd : 0 < d) (hdL : d < L)
    (hr : r < 2) (hstart : h ≤ 2*d+r) (hprev : 2*d+r < h+2)
    (hfit : 2*(L+d-1)+r < n) (U V : Perm (Fin n))
    (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val)
    (hV : ∀ x, (V x).val = intervalShiftTwo h (2*L) x.val)
    (i : Fin (2*d+1)) :
    (V*U⁻¹) (trackEmbedding hd hdL hfit i) =
      trackEmbedding hd hdL hfit (finRotate (2*d+1) i) := by
  apply Fin.ext
  rw [intervalDifference_on_track hd hdL hr hstart hprev U V hU hV _ (trackEmbedding_apply _ _ _ _),
    trackEmbedding_apply, trackIndex_rotate hd hdL]

private theorem intertwine_pow {α β : Type*} (g : Perm α) (f : Perm β)
    (e : β → α) (he : ∀ i, g (e i) = e (f i)) (p : ℕ) (i : β) :
    (g^p) (e i) = e ((f^p) i) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ', pow_succ', mul_apply, mul_apply, ih, he]

private theorem isCycleOn_of_intertwining {α β : Type*} [Finite β]
    (g : Perm α) (f : Perm β) (e : β ↪ α) (hf : f.IsCycleOn Set.univ)
    (he : ∀ i, g (e i) = e (f i)) : g.IsCycleOn (Set.range e) := by
  refine ⟨⟨?_,g.injective.injOn,?_⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨f i,(he i).symm⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨e (f⁻¹ i),⟨_,rfl⟩,by rw [he, show f (f⁻¹ i) = i from f.apply_symm_apply i]⟩
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    obtain ⟨p,hp⟩ := hf.exists_pow_eq' Set.finite_univ (Set.mem_univ i) (Set.mem_univ j)
    exact ⟨p, by rw [zpow_natCast, intertwine_pow g f e he, hp]⟩

private theorem rotate_order {s : ℕ} (hs : 2 ≤ s) : orderOf (finRotate s) = s := by
  classical
  rw [(isCycle_finRotate_of_le hs).orderOf, support_finRotate_of_le hs, Finset.card_univ, Fintype.card_fin]

/-- Raising the difference of the two shifts to the short track length kills
that track and leaves a single cycle on the longer track. -/
theorem intervalDifference_odd_power_isCycle {n L d : ℕ}
    (hd : 0 < d) (hdL : d+1 < L) (hfit : 2*L+(2*d+1) ≤ n)
    (U V : Perm (Fin n))
    (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val)
    (hV : ∀ x, (V x).val = intervalShiftTwo (2*d+1) (2*L) x.val) :
    ((V*U⁻¹)^(2*d+1)).IsCycle ∧ (((V*U⁻¹)^(2*d+1)).support).card = 2*d+3 := by
  classical
  let W := V*U⁻¹
  let p := 2*d+1
  let E : Fin (2*(d+1)+1) ↪ Fin n :=
    trackEmbedding (r := 0) (by omega : 0 < d+1) hdL (by omega)
  let O : Fin p ↪ Fin n :=
    trackEmbedding (r := 1) hd (by omega : d < L) (by omega)
  have he (i : Fin (2*(d+1)+1)) : W (E i) = E (finRotate (2*(d+1)+1) i) :=
    track_commute (by omega : 0 < d+1) hdL (by decide : (0:ℕ) < 2)
      (by omega) (by omega) (by omega) U V hU hV i
  have ho (i : Fin p) : W (O i) = O (finRotate p i) :=
    track_commute hd (by omega : d < L) (by decide : (1:ℕ) < 2)
      (by omega) (by omega) (by omega) U V hU hV i
  have hlen : 2 ≤ 2*(d+1)+1 := by omega
  have hsmallorder : orderOf (finRotate p) = p := rotate_order (by dsimp [p]; omega)
  have hbigorder : orderOf (finRotate (2*(d+1)+1)) = 2*(d+1)+1 := rotate_order hlen
  have hcop : p.Coprime (orderOf (finRotate (2*(d+1)+1))) := by
    have hodd : Odd p := ⟨d,rfl⟩
    rw [hbigorder, show 2*(d+1)+1 = 2+p by dsimp [p]; omega, Nat.coprime_add_self_right]
    exact hodd.coprime_two_right
  have hcycleR : ((finRotate (2*(d+1)+1))^p).IsCycle :=
    ((isCycle_finRotate_of_le hlen).pow_iff).mpr hcop
  have hsuppR : ((finRotate (2*(d+1)+1))^p).support = Finset.univ := by
    rw [(isCycle_finRotate_of_le hlen).support_pow_of_pos_of_lt_orderOf
        (by dsimp [p]; omega) (by rw [hbigorder]; dsimp [p]; omega),
      support_finRotate_of_le hlen]
  have hR : ((finRotate (2*(d+1)+1))^p).IsCycleOn Set.univ := by
    have hset : {x | ((finRotate (2*(d+1)+1))^p) x ≠ x} = Set.univ := by
      ext x
      change ((finRotate (2*(d+1)+1))^p) x ≠ x ↔ _
      simp only [← mem_support, hsuppR, Finset.mem_univ, Set.mem_univ]
    simpa only [hset] using hcycleR.isCycleOn
  have hcycleW : (W^p).IsCycleOn (Set.range E) :=
    isCycleOn_of_intertwining (W^p) ((finRotate (2*(d+1)+1))^p) E hR
      (intertwine_pow W (finRotate (2*(d+1)+1)) E he p)
  have hfixedO (i : Fin p) : (W^p) (O i) = O i := by
    rw [intertwine_pow W (finRotate p) O ho p,
      show (finRotate p)^p = 1 by simpa only [hsmallorder] using pow_orderOf_eq_one (finRotate p), one_apply]
  have hfix {x : Fin n} (hx : x ∉ Set.range E) : (W^p) x = x := by
    let q := x.val/2
    have hform : x.val = 2*q + x.val%2 := by dsimp [q]; omega
    rcases Nat.mod_two_eq_zero_or_one x.val with h0 | h1
    · have hx0 : x.val = 2*q+0 := by omega
      have hout : ¬ (q ≤ d+1 ∨ (L ≤ q ∧ q < L+(d+1))) := by
        intro H
        obtain ⟨i,hi⟩ := trackIndex_cases hdL H
        apply hx
        refine ⟨i, Fin.ext ?_⟩
        change 2*trackIndex L (d+1) i + 0 = _
        rw [hi,hx0]
      have hh := intervalDifference_on_track (by omega : 1 ≤ d+1) hdL (by decide : (0:ℕ) < 2)
        (by omega : 2*d+1 ≤ 2*(d+1)+0) (by omega : 2*(d+1)+0 < (2*d+1)+2) U V hU hV x hx0
      rw [trackMove_of_outside hout, ← hx0] at hh
      exact Function.IsFixedPt.perm_pow (Fin.ext hh) p
    · have hx1 : x.val = 2*q+1 := by omega
      by_cases H : q ≤ d ∨ (L ≤ q ∧ q < L+d)
      · obtain ⟨i, hi⟩ := trackIndex_cases (by omega : d < L) H
        have heq : O i = x := Fin.ext (by change 2*trackIndex L d i + 1 = _; rw [hi,hx1])
        simpa only [heq] using hfixedO i
      · have hh := intervalDifference_on_track (by omega : 1 ≤ d) (by omega : d < L)
          (by decide : (1:ℕ) < 2) (le_refl (2*d+1))
          (by omega : 2*d+1 < (2*d+1)+2) U V hU hV x hx1
        rw [trackMove_of_outside H, ← hx1] at hh
        exact Function.IsFixedPt.perm_pow (Fin.ext hh) p
  have hne : (Set.range E).Nontrivial := by
    refine ⟨E 0,⟨0,rfl⟩,E 1,⟨1,rfl⟩,fun he => ?_⟩
    have hv := congrArg Fin.val (E.injective he)
    change (0:ℕ) = 1 % (2*(d+1)+1) at hv
    rw [Nat.mod_eq_of_lt (by omega)] at hv
    omega
  have hsupport : (W^p).support = Finset.univ.map E := by
    ext x
    rw [mem_support,Finset.mem_map]
    simp only [Finset.mem_univ,true_and]
    exact ⟨fun hx => by_contra fun hn => hx (hfix hn),
      fun hx => hcycleW.apply_ne hne hx⟩
  refine ⟨isCycle_iff_exists_isCycleOn.mpr ⟨Set.range E,hne,hcycleW,
    fun x hx => by_contra fun H => hx (hfix H)⟩, ?_⟩
  change (W^p).support.card = _
  rw [hsupport, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  omega

private theorem shiftTwo_conj_forward {n m L : ℕ} (hm : m ≤ n) (hs : 2*L ≤ m)
    (hL : 1 ≤ L) (U : Perm (Fin n))
    (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val)
    (x : Fin n) :
    ((rev n n * rev n m * U * (rev n n * rev n m)⁻¹) x).val =
      intervalShiftTwo (n-m) (2*L) x.val := by
  let P := rev n n * rev n m
  let y := P⁻¹ x
  have hy := forward_product_val hm y
  have hx : P y = x := P.apply_symm_apply x
  rw [hx] at hy
  change (P (U y)).val = _
  by_cases hi : y.val < 2*L
  · rw [ite_eq_left (by omega : y.val < m)] at hy
    have hu : (U y).val = (y.val+2)%(2*L) := by simp [hU, intervalShiftTwo, hi]
    have hu' : (U y).val < m := by
      rw [hu]
      exact (Nat.mod_lt _ (by omega)).trans_le hs
    rw [forward_product_val hm (U y), ite_eq_left hu', hu, intervalShiftTwo,
      ite_eq_left (by omega : n-m ≤ x.val ∧ x.val < n-m+2*L)]
    rw [show x.val-(n-m) = y.val by omega]
    omega
  · have hu : U y = y := Fin.ext (by simp [hU, intervalShiftTwo, hi])
    rw [hu,hx,intervalShiftTwo]
    apply (ite_eq_right ?_).symm
    intro h
    split_ifs at hy <;> omega

private theorem shiftTwo_conj_reflect {n L : ℕ} (hs : 2*L ≤ n) (hL : 1 ≤ L)
    (U : Perm (Fin n)) (hU : ∀ x, (U x).val = intervalShiftTwo 0 (2*L) x.val)
    (x : Fin n) :
    ((rev n n * U⁻¹ * rev n n) x).val = intervalShiftTwo (n-2*L) (2*L) x.val := by
  have hrev (u : Fin n) : (rev n n u).val = n-1-u.val := by
    simp [rev_val]
  change (rev n n (U⁻¹ (rev n n x))).val = _
  rw [hrev, prefixShiftTwo_inv hL U hU, hrev, intervalShiftTwo_val hL]
  have hx := x.isLt
  split_ifs <;> omega

/-- In the odd-track bulk regime, the original generators contain a single
cycle on exactly `min (n-m) (m+k-n) + 2` positions. -/
theorem exists_bulk_odd_track_cycle {n m k : ℕ} (hm : m < n) (hk : k < m)
    (hbulk : n ≤ m+k) (hcop : Nat.Coprime (n-m) (n-k))
    (ha : Odd (n-m)) (hb : Odd (n-k)) (ht : Odd (m+k-n))
    (hsmall : 3 ≤ min (n-m) (m+k-n)) :
    ∃ W ∈ group n m k, W.IsCycle ∧ W.support.card = min (n-m) (m+k-n)+2 := by
  let a := n-m
  let b := n-k
  let t := m+k-n
  let h := min a t
  obtain ⟨la,hla⟩ := ha
  obtain ⟨lb,hlb⟩ := hb
  let L := la+lb+1
  have hsupport : (n-m)+(n-k) = 2*L := by dsimp [L]; omega
  have hfull : n = 2*L+t := by dsimp [t]; omega
  have hab : a < b := by dsimp [a,b]; omega
  have hle : h ≤ a := min_le_left _ _
  have ht' : h ≤ t := min_le_right _ _
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hodd : Odd h := by
    by_cases hh : a ≤ t
    · rw [show h=a from min_eq_left hh]
      exact ⟨la,hla⟩
    · rw [show h=t from min_eq_right (le_of_not_ge hh)]
      exact ht
  obtain ⟨d,hd⟩ := hodd
  have hdpos : 0 < d := by change 3 ≤ h at hsmall; omega
  have hdL : d+1 < L := by change a+b=2*L at hsupport; omega
  have hfit : 2*L+(2*d+1) ≤ n := by omega
  have hEven : Even ((n-m)+(n-k)) := ⟨L, by omega⟩
  obtain ⟨U,hUmem,hU₀⟩ := exists_bulk_shift_two hm hk hbulk hcop hEven
  have hU (x : Fin n) : (U x).val = intervalShiftTwo 0 (2*L) x.val := by
    simpa [intervalShiftTwo, hsupport] using hU₀ x
  obtain ⟨V,hVmem,hV⟩ : ∃ V ∈ group n m k, ∀ x : Fin n,
      (V x).val = intervalShiftTwo (2*d+1) (2*L) x.val := by
    by_cases hh : a ≤ t
    · let P := rev n n * rev n m
      have hP : P ∈ group n m k := (group n m k).mul_mem (revN_mem n m k) (revM_mem n m k)
      refine ⟨P*U*P⁻¹, (group n m k).mul_mem ((group n m k).mul_mem hP hUmem)
        ((group n m k).inv_mem hP), fun x => ?_⟩
      have ha' : n-m = 2*d+1 := by change a = _; rw [← hd, show h = a from min_eq_left hh]
      simpa only [ha'] using shiftTwo_conj_forward hm.le (by dsimp [a,t] at hh; omega) hL U hU x
    · let R := rev n n
      have hR : R ∈ group n m k := revN_mem n m k
      refine ⟨R*U⁻¹*R, (group n m k).mul_mem ((group n m k).mul_mem hR
        ((group n m k).inv_mem hUmem)) hR, fun x => ?_⟩
      have ht₀ : n-2*L = 2*d+1 := by rw [← hd, show h = t from min_eq_right (le_of_not_ge hh)]; omega
      simpa only [ht₀] using shiftTwo_conj_reflect (by omega) hL U hU x
  obtain ⟨hcycle,hcard⟩ := intervalDifference_odd_power_isCycle hdpos hdL hfit U V hU hV
  refine ⟨(V*U⁻¹)^(2*d+1), (group n m k).pow_mem
    ((group n m k).mul_mem hVmem ((group n m k).inv_mem hUmem)) _, hcycle, ?_⟩
  rw [hcard]
  change 2*d+3 = h+2
  omega

end KiwiLean.Wave16_2

#print axioms KiwiLean.Wave16_2.intervalDifference_odd_power_isCycle
#print axioms KiwiLean.Wave16_2.exists_bulk_odd_track_cycle
