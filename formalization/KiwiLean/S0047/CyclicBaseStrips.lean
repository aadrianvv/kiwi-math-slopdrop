import KiwiLean.S0047.ProtectedStripCapacity
import KiwiLean.S0047.CyclicBaseIntervals
import KiwiLean.S0047.SignedTwoBandCut
import KiwiLean.S0047.SignedHorizontalCut
namespace KiwiLean.S0047.BaseCert
open OAI.Saxl Cut
noncomputable section

def needLow (n q:ℕ)(l u:ℕ→ℕ)(i k:ℕ):Bool:=
  decide (k≤l i) || decide (mass n (upperCut u i (k-1))<q)
def needHigh (n q:ℕ)(l u:ℕ→ℕ)(i k:ℕ):Bool:=
  decide (u i≤k) || decide (q<mass n (lowerCut l i (k+1)))
theorem needLow_sound {n q i k:ℕ}{f l u:ℕ→ℕ} (mono:Antitone f)(tot:mass n f=q)(b:Between n f l u)
    (hi:i<n) (check:needLow n q l u i k=true):k≤f i:=by
  simp only [needLow,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with h|h
  · exact h.trans (b i hi).1
  · by_contra! no
    have H:=upper_between mono b (i:=i) (k:=k-1) (by omega)
    have :=mass_mono (fun j hj=>(H j hj).2);omega
theorem needHigh_sound {n q i k:ℕ}{f l u:ℕ→ℕ} (mono:Antitone f)(tot:mass n f=q)(b:Between n f l u)
    (hi:i<n) (check:needHigh n q l u i k=true):f i≤k:=by
  simp only [needHigh,Bool.or_eq_true,decide_eq_true_eq] at check
  rcases check with h|h
  · exact (b i hi).2.trans h
  · by_contra! no
    have H:=lower_between mono b (i:=i) (k:=k+1) (by omega)
    have :=mass_mono (fun j hj=>(H j hj).1);omega

def stripFits (n d:ℕ) (l u:ℕ→ℕ) (v:List ℕ):Bool:=
  (List.range n).all fun i=>needLow n n l u i (readRow v i) &&
    (decide (n≤ i+d) || needHigh n n l u (i+d) (readRow v i))

theorem stripFits_sound {μ ν:YoungDiagram}{n d:ℕ}(hn:μ.card=n)(hv:ν.card≤n)
    {l u:ℕ→ℕ}(b:Between n μ.rowLen l u) (ok:stripFits n d l u ν.rowLens=true):
    ν≤μ ∧ shaveRows μ d≤ν:=by
  have E(i:ℕ)(hi:i<n):ν.rowLen i≤μ.rowLen i ∧ μ.rowLen (i+d)≤ν.rowLen i:=by
    have G:=List.all_eq_true.mp ok i (List.mem_range.mpr hi)
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,readRow_rowLens] at G
    have massE:= (physical_mass μ hn.le).trans hn
    refine ⟨needLow_sound μ.rowLen_anti massE b hi G.1,?_⟩
    rcases G.2 with large|hp
    · rw [physical_zero μ hn.le _ large];omega
    · by_cases T:i+d<n
      · exact needHigh_sound μ.rowLen_anti massE b T hp
      · rw [physical_zero μ hn.le _ (by omega)];omega
  constructor
  · rintro ⟨i,j⟩ hit
    have S:=YoungDiagram.mem_iff_lt_rowLen.mp hit
    by_cases H:i<n
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (S.trans_le (E i H).1)
    · rw [physical_zero ν hv _ (by omega)] at S;omega
  · rintro ⟨i,j⟩ hit
    have S:=YoungDiagram.mem_iff_lt_rowLen.mp (shave_mem.mp hit)
    by_cases H:i<n
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (S.trans_le (E i H).2)
    · rw [physical_zero μ hn.le _ (by omega)] at S;omega

def validCode (q:ℕ) (v:List ℕ):Bool:=decide (v.SortedGE ∧ (∀i∈v,0< i) ∧ v.sum=q)
def tri (m:ℕ):ℕ:=m*(m+1)/2

def CodeSupport (m:ℕ) (v:List ℕ) (p:Bool):Prop:=
  validCode (tri m) v=true ∧ ∀μ:YoungDiagram,μ.rowLens=v→∀t:Tableau (staircase m).card μ,HasSignedCyclic t p

theorem realize {m:ℕ}{v:List ℕ}(valid:validCode (tri m) v=true):
    ∃ν:YoungDiagram,ν.rowLens=v ∧ ν.card=(staircase m).card:=by
  unfold validCode at valid
  have E:=of_decide_eq_true valid
  let ν:=YoungDiagram.ofRowLens v E.1
  have V:ν.rowLens=v:=YoungDiagram.rowLens_ofRowLens_eq_self E.2.1
  refine ⟨ν,V,?_⟩
  rw [←ν.sum_rowLens_eq_card,V,staircase_card];exact E.2.2

theorem one_of_checked {m:ℕ}{v:List ℕ}{p:Bool}(old:CodeSupport m v p)
    {μ:YoungDiagram}(t:Tableau (staircase (m+1)).card μ){l u:ℕ→ℕ} (b:Between (tri (m+1)) μ.rowLen l u)
    (ok:stripFits (tri (m+1)) 1 l u v=true):HasSignedCyclic t p:=by
  obtain ⟨ν,V,hv⟩:=realize old.1
  let s:=canonicalTableau ν hv
  have sz:μ.card=(staircase (m+1)).card:=by simpa using (Fintype.card_congr t).symm
  have a:μ.card=tri (m+1):=sz.trans (staircase_card _)
  have f:ν.card≤tri (m+1):=by unfold tri;rw [←staircase_card,hv,staircase_card_succ];omega
  rw [←V] at ok
  obtain ⟨L,R⟩:=stripFits_sound a f b ok
  exact signed_horizontal_cut m t s (strip_of_shave L R) p (old.2 ν V s)

theorem four_of_checked {m:ℕ}(hm:1≤m){v:List ℕ}(old:∀p,CodeSupport m v p)
    {μ:YoungDiagram}(t:Tableau (staircase (m+2)).card μ){l u:ℕ→ℕ} (b:Between (tri (m+2)) μ.rowLen l u)
    (ok:stripFits (tri (m+2)) 4 l u v=true):∀p,HasSignedCyclic t p:=by
  obtain ⟨ν,V,hv⟩:=realize (old true).1
  let s:=canonicalTableau ν hv
  have sz:μ.card=(staircase (m+2)).card:=by simpa using (Fintype.card_congr t).symm
  have a:μ.card=tri (m+2):=sz.trans (staircase_card _)
  have f:ν.card≤tri (m+2):=by unfold tri;rw [←staircase_card,hv,staircase_card_succ,staircase_card_succ];omega
  rw [←V] at ok
  obtain ⟨L,R⟩:=stripFits_sound a f b ok
  obtain ⟨bs,len,chain⟩:=bounded_strip_chain 4 L R
  exact double_two_band_cut m hm t s chain len.le (fun p=>(old p).2 ν V s)
#print axioms stripFits_sound
#print axioms one_of_checked
#print axioms four_of_checked
end
end KiwiLean.S0047.BaseCert
