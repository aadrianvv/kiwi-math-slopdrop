import ExactP3aFiniteKernel
import P3aOnsetShift

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

private theorem digitSection_comp {α : Type*} [Semiring α] (a b r s : ℕ) (F : α⟦X⟧) :
    digitSection b s (digitSection a r F) = digitSection (a*b) (a*s+r) F := by
  ext n
  simp only [coeff_digitSection]
  apply congrArg (fun z => PowerSeries.coeff z F)
  ring

private theorem digitSection_one {α : Type*} [Semiring α] (F : α⟦X⟧) :
    digitSection 1 0 F=F := by ext n; simp

/-- Finite kernel at a positive power of b implies finite kernel at b itself. -/
theorem finite_digit_kernel_of_power {b m : ℕ} (hb : 1<b) (hm : 0<m)
    (F : ℤ⟦X⟧) (S : Set ℤ⟦X⟧) (hS : S.Finite) (hF : F∈S)
    (hclosed : ∀ F∈S,∀ j<b^m,digitSection (b^m) j F∈S) :
    ∃ T : Set ℤ⟦X⟧, T.Finite ∧ F∈T ∧ ∀ G∈T,∀ j<b,digitSection b j G∈T := by
  let I := {p : ℕ×ℕ | p.1<m ∧ p.2<b^p.1}
  have hI : I.Finite := by
    refine ((Set.finite_lt_nat m).prod (Set.finite_lt_nat (b^m))).subset ?_
    rintro ⟨r,s⟩ ⟨hr,hs⟩
    exact ⟨hr,hs.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩
  let T := (fun x : (ℕ×ℕ)×ℤ⟦X⟧ => digitSection (b^x.1.1) x.1.2 x.2) '' (I ×ˢ S)
  have init (G : ℤ⟦X⟧) (hG : G∈S) : G∈T := by
    exact ⟨((0,0),G),⟨⟨hm,by simp⟩,hG⟩,by simp [digitSection_one]⟩
  refine ⟨T,(hI.prod hS).image _,init F hF,?_⟩
  rintro _ ⟨⟨⟨r,s⟩,G⟩,⟨⟨hr,hs⟩,hG⟩,rfl⟩ j hj
  change r<m at hr
  change s<b^r at hs
  change digitSection b j (digitSection (b^r) s G) ∈ T
  rw [digitSection_comp,←pow_succ]
  have hjs : b^r*j+s<b^(r+1) := by
    rw [pow_succ]
    have hmul := Nat.mul_le_mul_left (b^r) (show j+1≤b by omega)
    rw [Nat.mul_succ] at hmul
    omega
  by_cases hn : r+1<m
  · exact ⟨((r+1,b^r*j+s),G),⟨⟨hn,hjs⟩,hG⟩,rfl⟩
  · have hre : r+1=m := by omega
    rw [hre] at hjs ⊢
    exact init _ (hclosed G hG _ hjs)

/-- The original set has a finite digit kernel in the actual common base,
not only in the dilating power used in the Mahler equation. -/
theorem counts_have_common_base_kernel {ι : Type*} [Fintype ι]
    (hd : 1<Fintype.card ι) (w : ι→ℕ) (hw : ∀ i,0<w i)
    (A : Set ℕ) (N c : ℕ) (hc : 0<c)
    (hcount : ∀ n≥N,repCount w A n=c) :
    ∃ (b : ℕ) (k : ι→ℕ) (S : Set ℤ⟦X⟧),
      1<b ∧ (∀ i,w i=b^k i) ∧ S.Finite ∧ characteristicSeries A∈S ∧
        ∀ F∈S,∀ j<b,digitSection b j F∈S := by
  have hex := (infinite_of_eventual_positive hc hcount).nonempty
  let a := Nat.find hex
  have ha : a∈A := Nat.find_spec hex
  let B : Set ℕ := {x | x+a∈A}
  have hB0 : 0∈B := by simpa [B] using ha
  have hAB : (fun x : ℕ => x+a) '' B=A := by
    ext t
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro ht
      have h := Nat.find_min' hex ht
      exact ⟨t-a,by change t-a+a∈A; rwa [Nat.sub_add_cancel h],Nat.sub_add_cancel h⟩
  have hshift : characteristicSeries A = (PowerSeries.X:ℤ⟦X⟧)^a*characteristicSeries B := by
    ext n
    rw [PowerSeries.coeff_X_pow_mul']
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    by_cases hn : a≤n
    · rw [ite_eq_left hn]
      have hmem : n∈A ↔ n-a∈B := by change _ ↔ n-a+a∈A; rw [Nat.sub_add_cancel hn]
      rw [hmem]
    · have hnot : n∉A := fun hh => hn (Nat.find_min' hex hh)
      simp [hn,hnot]
  have hcn := hAB.symm ▸ hcount
  obtain ⟨_,hBC⟩ := (translated_onset_iff w B a N c hc).mp hcn
  obtain ⟨b,m,β,hβ,k,M,K,G,hb,hm,he,_,hk,_,_,hF,hG⟩ :=
    normalized_counts_have_polynomial_mahler_form hd w hw B hB0 _ c hc hBC
  let M' := Polynomial.X^a*M
  have hF' : characteristicSeries A=(M':ℤ⟦X⟧)*(G:ℤ⟦X⟧) := by
    rw [hshift,hF]
    simp [M',mul_assoc]
  have hB : BooleanSeries ((M':ℤ⟦X⟧)*(G:ℤ⟦X⟧)) := by
    rw [←hF']
    intro n
    simp only [characteristicSeries,PowerSeries.coeff_mk]
    split <;> simp
  let S := (fun P : ℤ[X] => (P:ℤ⟦X⟧)*(G:ℤ⟦X⟧)) '' {P | MahlerReachable β K M' P}
  have hs : S.Finite := (finite_reachable_mahler_states _ hβ G K M' hG hB).image _
  have hf : characteristicSeries A∈S := ⟨M',MahlerReachable.start,hF'.symm⟩
  have hclose : ∀ F∈S,∀ j<β,digitSection β j F∈S := by
    intro F hF j hj
    obtain ⟨P,hP,rfl⟩ := hF
    rw [mahler_state_step_identity β (Nat.zero_lt_one.trans hβ) (G:ℤ⟦X⟧) K P hG j hj]
    exact ⟨_,MahlerReachable.step hP j hj,rfl⟩
  rw [he] at hclose
  obtain ⟨T,hT,hTF,hTc⟩ := finite_digit_kernel_of_power hb hm _ S hs hf hclose
  exact ⟨b,k,T,hb,hk,hT,hTF,hTc⟩

#print axioms counts_have_common_base_kernel
end KiwiLean.P3a
