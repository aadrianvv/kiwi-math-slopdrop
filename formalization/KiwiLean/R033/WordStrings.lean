import KiwiLean.R033.WordMargin
/-! An actual word of either of two support values for every sufficiently
large even length. Concatenation is by even powers, so the two-sided
margin remains fixed no matter how many blocks are needed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
def evalWord : List ℝ→ℝ→ℝ
  | [],_ => 0
  | a::xs,x => a+x*evalWord xs x

theorem word_append (u v:List ℝ) (x:ℝ):
    evalWord (u++v) x=evalWord u x+x^u.length*evalWord v x:=by
  induction u with
  | nil=>simp [evalWord]
  | cons a u ih=>simp only [List.cons_append,evalWord,List.length_cons,ih,pow_succ];ring

theorem evenMass_next (m:ℕ) (x:ℝ):evenMass (m+1) x=1+(x^2)*evenMass m x:=by
  unfold evenMass;rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_zero,pow_succ'];ring
theorem evenMass_add (m n:ℕ) (x:ℝ):evenMass (m+n) x=evenMass m x+(x^2)^m*evenMass n x:=by
  induction m with
  | zero=>simp [evenMass]
  | succ m ih=>rw [Nat.succ_add,evenMass_next,ih,evenMass_next m,pow_succ];ring

def supportMotif (a c:ℝ):ℕ→List ℝ
  | 0=>[a,c]
  | m+1=>a::a::supportMotif a c m
theorem motif_len (a c:ℝ) (m:ℕ):(supportMotif a c m).length=2*(m+1):=by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [supportMotif,List.length_cons,ih];omega
theorem motif_support (a c:ℝ) (m:ℕ):∀z∈supportMotif a c m,z=a ∨ z=c:=by
  induction m with
  | zero=>simp [supportMotif]
  | succ m ih=>
    intro z h
    simp only [supportMotif,List.mem_cons] at h
    rcases h with e|e|h
    · exact Or.inl e
    · exact Or.inl e
    exact ih _ h
theorem motif_eval (a c:ℝ) (m:ℕ) (x:ℝ):evalWord (supportMotif a c m) x=endWord a c m x:=by
  induction m with
  | zero=>simp [supportMotif,evalWord,endWord,evenMass];ring
  | succ m ih=>simp only [supportMotif,evalWord,ih,endWord,evenMass_next,pow_succ];ring

def GoodString (a c δ κ:ℝ) (n:ℕ):Prop :=
  ∃l:List ℝ,l.length=2*n ∧ (∀z∈l,z=a ∨ z=c) ∧ ∀x,|x|≤1+δ→κ*evenMass n x≤evalWord l x
theorem goodString_add {a c δ κ:ℝ} {m n:ℕ} (u:GoodString a c δ κ m) (v:GoodString a c δ κ n):
    GoodString a c δ κ (m+n):=by
  obtain ⟨l,hl,S,F⟩:=u;obtain ⟨p,hp,T,G⟩:=v
  refine ⟨l++p,by rw [List.length_append,hl,hp,Nat.mul_add],?_,?_⟩
  · intro z hz;rcases List.mem_append.mp hz with h|h
    · exact S _ h
    · exact T _ h
  · intro x hx
    rw [word_append,hl,pow_mul,evenMass_add]
    nlinarith only [F x hx,mul_le_mul_of_nonneg_left (G x hx) (pow_nonneg (sq_nonneg x) m)]

theorem goodString_repeat {a c δ κ:ℝ} {m:ℕ} (u:GoodString a c δ κ m)(j:ℕ):
    GoodString a c δ κ (j*m):=by
  induction j with
  | zero=>exact ⟨[],by simp,by simp,by simp [evenMass,evalWord]⟩
  | succ j ih=>rw [Nat.succ_mul];exact goodString_add ih u

theorem two_letter_support_strings {a c:ℝ} (ha:0<a) (ca:c<a):
    ∃δ κ:ℝ,0<δ ∧ 0<κ ∧ ∃N:ℕ,∀n,N≤n→GoodString a c δ κ n:=by
  obtain ⟨m,hm⟩:=exists_nat_gt ((-a-min c 0)/a)
  have eg:0<a*(m:ℝ)+a+min c 0:=by have J:=(div_lt_iff₀ ha).mp hm;nlinarith only [J]
  have eg':0<a*((m+1:ℕ):ℝ)+a+min c 0:=by push_cast;linarith
  obtain ⟨d,k,dp,kp,H⟩:=robust_endword ha ca m eg
  obtain ⟨e,j,ep,jp,J⟩:=robust_endword ha ca (m+1) eg'
  let δ:=min d e;let κ:=min k j
  have one:GoodString a c δ κ (m+1):=by
    refine ⟨supportMotif a c m,motif_len _ _ _,motif_support _ _ _,?_⟩
    intro x hx;rw [motif_eval]
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (evenMass_nonneg _ _)).trans (H x (by dsimp only [δ] at hx;linarith only [hx,min_le_left d e]))
  have two:GoodString a c δ κ ((m+1)+1):=by
    refine ⟨supportMotif a c (m+1),motif_len _ _ _,motif_support _ _ _,?_⟩
    intro x hx;rw [motif_eval]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (evenMass_nonneg _ _)).trans (J x (by dsimp only [δ] at hx;linarith only [hx,min_le_right d e]))
  refine ⟨δ,κ,lt_min dp ep,lt_min kp jp,(m+1)^2,?_⟩
  intro n hn
  obtain ⟨u,v,E⟩:=stable_pair_length (m+1) (by omega) hn
  rw [E];exact goodString_add (goodString_repeat one u) (goodString_repeat two v)
#print axioms two_letter_support_strings
end KiwiLean.R033
