import KiwiLean.R404.Dec23NolinMinimumStartSeal
/-! Literal first bad square, with infinity on the empty set, and
word-specific constants/minimum inner radii as in Nolin 2008, Thm 26.
Only homogeneous laws versus the fair law are required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Nolin
open Real Set Function Relation MeasureTheory Filter KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def firstSquareLength (ε:ℝ)(p:Icc (0:ℝ) 1):WithTop ℕ:=
  if h:∃n,below ε p n then (Nat.find h:ℕ) else ⊤

theorem noEarlier_iff_le_firstSquare (ε:ℝ)(p:Icc (0:ℝ) 1)(t:ℕ):
    NoEarlier ε p t ↔ (t:WithTop ℕ)≤firstSquareLength ε p:=by
  by_cases H:∃n,below ε p n
  · rw [firstSquareLength,dite_eq_left H]
    constructor
    · intro early
      have ht:t≤Nat.find H:=by
        by_contra! less
        exact early _ less (Nat.find_spec H)
      exact_mod_cast ht
    · intro cast n nt
      have ht:t≤Nat.find H:=by exact_mod_cast cast
      exact Nat.find_min H (nt.trans_le ht)
  · rw [firstSquareLength,dite_eq_right H]
    exact ⟨fun _=>le_top,fun _ n _ hit=>H ⟨n,hit⟩⟩

def QualifiedWord (ε:ℝ){j:ℕ}(w:MixedWord j):Prop:=
  ∃N:ℕ,∃G:ℝ,∀(s t:ℕ),N≤s→s+1<t→∀p:Icc (0:ℝ) 1,p≠critical→
    (t:WithTop ℕ)≤firstSquareLength ε p → weight p w s t≤G*weight critical w s t

private theorem finite_arity_constants {ε:ℝ}{j:ℕ}(each:∀w:MixedWord j,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ 1≤G ∧ ∀(w:MixedWord j)(s t:ℕ),N≤s→s+1<t→
      ∀p:Icc (0:ℝ) 1,NoEarlier ε p t→weight p w s t≤G*weight critical w s t:=by
  classical
  choose counts cost good using each
  let N:=1+∑w,counts w
  let G:ℝ:=1+∑w,|cost w|
  have N1:1≤N:=by dsimp only [N];omega
  have G1:1≤G:=by dsimp only [G];linarith only [Finset.sum_nonneg (s:=Finset.univ) (fun w _=>abs_nonneg (cost w))]
  refine ⟨N,G,N1,G1,?_⟩
  intro w s t ns st p h
  by_cases ref:p=critical
  · subst p;exact le_mul_of_one_le_left measureReal_nonneg G1
  have ns':counts w≤s:=by
    have le:counts w≤∑v,counts v:=Finset.single_le_sum (f:=counts) (fun _ _=>Nat.zero_le _) (Finset.mem_univ w)
    dsimp only [N] at ns;omega
  have upper:cost w≤G:=by
    have le:|cost w|≤∑v,|cost v|:=Finset.single_le_sum (f:=fun v=>|cost v|) (fun _ _=>abs_nonneg _) (Finset.mem_univ w)
    dsimp only [G];linarith only [le,le_abs_self (cost w)]
  exact (good w s t ns' st p ref ((noEarlier_iff_le_firstSquare ε p t).1 h)).trans
    (mul_le_mul_of_nonneg_right upper measureReal_nonneg)

theorem high_start_of_nolin_words {ε:ℝ} (four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w):
    ∃N:ℕ,∃G:ℝ,1≤N ∧ HighStartWords N ε G:=by
  obtain ⟨N,G,N1,G1,g⟩:=finite_arity_constants four
  obtain ⟨M,F,_M1,_F1,f⟩:=finite_arity_constants six
  refine ⟨max N M,max G F,N1.trans (le_max_left _ _),⟨G1.trans (le_max_left _ _),?_⟩⟩
  intro j which w s t sz gap p good
  rcases which with rfl|rfl
  · exact (g w s t ((le_max_left N M).trans sz) gap p good).trans
      (mul_le_mul_of_nonneg_right (le_max_left G F) measureReal_nonneg)
  · exact (f w s t ((le_max_right N M).trans sz) gap p good).trans
      (mul_le_mul_of_nonneg_right (le_max_right G F) measureReal_nonneg)

theorem windows_from_published_word_ranges {D:ℝ→Set Site}{B:ℝ}(disks:PhysicalArm.DiskMasks D B)
    (raw:PaperArmUpper D){ε β:ℝ}(eps:ε<1/2)(four:∀w:MixedWord 4,QualifiedWord ε w)
    (six:∀w:MixedWord 6,QualifiedWord ε w)(b0:0<β)(b1:β<11/12)
    {c η:ℝ}(hc:0<c)(he:0<η)(one:DiskPrefactor c η):
    ∃b:ℝ,0<b ∧ (∃U:ℝ,1≤U ∧ Clock.Window b U) ∧
    ∃V:ℝ,0≤V ∧ ∀(z:Site)(s t:ℕ),1≤s → s<t → ∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)| *(t:ℝ)^(3/4:ℝ)≤b →
      (siteLaw p).real {ω|AnnularShortcutSixArms ω z s t}≤V*((s:ℝ)/(t:ℝ))^(2+β):=by
  obtain ⟨N,G,N1,words⟩:=high_start_of_nolin_words four six
  exact window_from_nolin_minimum_start disks raw N1 eps words b0 b1 hc he one

#print axioms noEarlier_iff_le_firstSquare
#print axioms high_start_of_nolin_words
#print axioms windows_from_published_word_ranges
end KiwiLean.R404.Triangular.Nolin