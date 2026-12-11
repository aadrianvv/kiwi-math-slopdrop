import KiwiLean.PavingExtremal.Wave49_1Rank3Sharp

namespace KiwiLean.Wave49_1
variable {E : Type*} [DecidableEq E] [Fintype E]

theorem choose_two_times (n : ℕ) : 2*n.choose 2=n*(n-1) := by
  have h := Nat.choose_succ_right_eq n 1
  simpa [Nat.choose_one_right,mul_comm] using h

theorem choose_three_times (n : ℕ) : 6*n.choose 3=n*(n-1)*(n-2) := by
  have h := Nat.choose_succ_right_eq n 2
  have h' := choose_two_times n
  calc
    6*n.choose 3=2*(n.choose 3*3) := by ring
    _=2*(n.choose 2*(n-2)) := by rw [h]
    _=n*(n-1)*(n-2) := by rw [←h']; ring

theorem line_bound_times (H : Finset E) (hH : 1≤H.card) (hs : 1≤(outside H).card) :
    2*lineBound H=(outside H).card*(H.card-1)*(Fintype.card E-1) := by
  let s := (outside H).card
  let h := H.card
  change 2*(s*h.choose 2+s.choose 2*(h-1))=s*(h-1)*(Fintype.card E-1)
  have e : Fintype.card E-1=(s-1)+h := by have := outside_plus_inside H; change s+h=Fintype.card E at this; omega
  calc
    _=s*(2*h.choose 2)+(2*s.choose 2)*(h-1) := by ring
    _=s*(h-1)*(Fintype.card E-1) := by rw [choose_two_times,choose_two_times,e]; ring

theorem rank3_numeric (P : Hyperplanes E 3) (hN : 5≤Fintype.card E) (H : Finset E)
    (hH : H∈P.blocks) (hMax : ∀ G∈P.blocks,G.card≤H.card) :
    (Fintype.card E-1)*(Fintype.card E-3)≤(bases P).card ∧
    ((bases P).card=(Fintype.card E-1)*(Fintype.card E-3) →
      (outside H).card=2 ∧ (bases P).card=lineBound H) := by
  let N := Fintype.card E
  let h := H.card
  let s := (outside H).card
  have hsum : s+h=N := outside_plus_inside H
  have hh : 2≤h := P.size_low H hH
  have hco : h≤N-2 := P.coloopless H hH
  have hs : 2≤s := by omega
  change (N-1)*(N-3)≤(bases P).card ∧
    ((bases P).card=(N-1)*(N-3) → s=2 ∧ (bases P).card=lineBound H)
  by_cases ht : 3≤h
  · have he : (s-2)*(h-3)+2*(N-3)=s*(h-1) := by
      have a : (s-2)+2=s := by omega
      have b : (h-3)+3=h := by omega
      have c : (h-1)+1=h := by omega
      have d : (N-3)+3=N := by omega
      nlinarith
    have hf := line_bound_times H (by omega) (by omega)
    change 2*lineBound H=s*(h-1)*(N-1) at hf
    rw [←he,add_mul] at hf
    have heq : 2*lineBound H = 2*((N-1)*(N-3))+(s-2)*(h-3)*(N-1) := by
      rw [hf]; ring
    have hl : lineBound H≤(bases P).card := fixed_line_lower P H hH
    constructor
    · omega
    · intro he'
      have hbe : (bases P).card=lineBound H := by omega
      by_contra! hn
      have hse : s≠2 := fun eq => hn eq hbe
      obtain ⟨x,hx,G,hG,hGe,_⟩ := equality_two_lines P H hH hs hbe
      have hxO : x∉outside H := fun q => (Finset.mem_sdiff.mp q).2 hx
      have hGc : G.card=s+1 := by rw [hGe,Finset.card_insert_of_notMem hxO]
      have hgmax : G.card≤h := hMax G hG
      have hh' : 4≤h := by omega
      have hnprod : 0<(s-2)*(h-3)*(N-1) := by
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
  · have hsumZero : ∑ G∈P.blocks,G.card.choose 3=0 := by
      apply Finset.sum_eq_zero
      intro G hG
      exact Nat.choose_eq_zero_of_lt (show G.card<3 from (hMax G hG).trans_lt (Nat.lt_of_not_ge ht))
    have hb := bases_card_plus_nonbases P (by decide)
    change (bases P).card+_ = N.choose 3 at hb
    rw [hsumZero,add_zero] at hb
    have e := choose_three_times N
    have he : (N-1)*(N-3)<N.choose 3 := by
      have a : (N-1)+1=N := by omega
      have b : (N-2)+2=N := by omega
      have c : (N-3)+3=N := by omega
      have H₁ : 0<N-1 := by omega
      have H₂ : 0<(N-4)*(N-5)+2 := by omega
      have d : (N-4)+4=N := by omega
      have f : (N-5)+5=N := by omega
      have a' : N*(N-2) = 6*(N-3)+((N-4)*(N-5)+(N-5)+3) := by nlinarith
      rw [mul_right_comm N (N-1),a',add_mul] at e
      have hp : 0<((N-4)*(N-5)+(N-5)+3)*(N-1) := Nat.mul_pos (by omega) H₁
      nlinarith only [e,hp]
    omega

#print axioms rank3_numeric
end KiwiLean.Wave49_1
