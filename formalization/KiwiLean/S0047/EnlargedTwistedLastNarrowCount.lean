import KiwiLean.S0047.EnlargedTwistedDeepNarrowCapacity

/-! Exact residual-slot count in the last width-five cases. Keeping the
selected short singleton slots literal avoids a spurious loss of one
column in the coarse clipped-area lower bound. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns ShortTail Shape Finset
open scoped BigOperators

def longCount {w:ℕ}(caps:Fin w→ℕ):ℕ :=
  (univ.filter fun j=>2≤caps j).card

theorem residual_count_of_no_short_one {w r:ℕ}(caps:Fin w→ℕ)
    (pos:∀j,0<caps j)(all:∀j,j.val<r→2≤caps j):
    (∑j:Fin w,min 1 (caps j-slimShort r j))=w:=by
  have E(j:Fin w):min 1 (caps j-slimShort r j)=1:=by
    by_cases h:j.val<r
    · have X:=all j h
      simp only [slimShort,ite_eq_left h];omega
    · have X:=pos j
      simp only [slimShort,ite_eq_right h,Nat.sub_zero];omega
  simp [E]

theorem residual_count_of_short_one {w r:ℕ}(caps:Fin w→ℕ)
    (pos:∀j,0<caps j)(fit:r≤w)(mono:∀i j:Fin w,i<j→caps j≤caps i)
    (one:∃i:Fin w,i.val<r ∧ caps i=1):
    (∑j:Fin w,min 1 (caps j-slimShort r j))=longCount caps+w-r ∧ longCount caps<r:=by
  classical
  obtain ⟨i,ir,io⟩:=one
  let sel:Finset (Fin w):=univ.filter fun j=>j.val<r
  let hard:Finset (Fin w):=univ.filter fun j=>2≤caps j
  have sr:sel.card=r:=by
    calc sel.card=Fintype.card {i:Fin w // i.val<r}:= (Fintype.card_of_subtype _ (fun j=>by simp [sel])).symm
         _=r:=Fintype.card_fin_lt_of_le fit
  have hs:hard⊆sel:=by
    intro j hj
    have hc:2≤caps j:=by simpa [hard] using hj
    have jr:j.val<r:=by
      by_contra! h
      have IJ:i<j:=by exact show i.val<j.val from by omega
      have M:=mono i j IJ
      omega
    simpa [sel] using jr
  have hp:hard⊂sel:=by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hs,?_⟩
    intro eq
    have im:i∈sel:=by simp [sel,ir]
    rw [←eq] at im
    have hh:2≤caps i:=by simpa [hard] using im
    omega
  have hc:hard.card<r:=by rw [←sr];exact Finset.card_lt_card hp
  let z:=fun j:Fin w=>min 1 (caps j-slimShort r j)
  have zs (j:Fin w)(hj:j∈sel):z j=if j∈hard then 1 else 0:=by
    have jr:j.val<r:=by simpa [sel] using hj
    have jp:=pos j
    by_cases q:j∈hard
    · have B:2≤caps j:=by simpa [hard] using q
      simp only [z,slimShort,ite_eq_left jr,ite_eq_left q];omega
    · have B:¬2≤caps j:=by simpa [hard] using q
      simp only [z,slimShort,ite_eq_left jr,ite_eq_right q];omega
  have zc(j:Fin w)(hj:j∈selᶜ):z j=1:=by
    have jr:¬j.val<r:=by simpa [sel] using hj
    have jp:=pos j
    simp only [z,slimShort,ite_eq_right jr,Nat.sub_zero];omega
  have selSum:(∑j∈sel,z j)=hard.card:=by
    calc
      _ = ∑j∈sel, (if j∈hard then 1 else 0) := sum_congr rfl zs
      _ = (sel.filter (fun j=>j∈hard)).card := (Finset.card_filter _ _).symm
      _ = hard.card := by congr 1;ext j;simp [and_iff_right_of_imp (fun h=>hs h)]
  have remSum:(∑j∈selᶜ,z j)=w-r:=calc
    _ = ∑_j∈selᶜ,(1:ℕ) := sum_congr rfl zc
    _ = _ := by simp [Finset.card_compl,sr]
  have split:=sel.sum_add_sum_compl z
  rw [selSum,remSum] at split
  change (∑j,z j)=hard.card+w-r ∧ hard.card<r
  exact ⟨by omega,hc⟩

theorem long_area_upper {w:ℕ}(caps:Fin w→ℕ)(bound:∀j,caps j≤5):
    (∑j,caps j)≤w+4*longCount caps:=by
  classical
  let S:=univ.filter fun j:Fin w=>2≤caps j
  have rank(j:Fin w):caps j≤1+(if j∈S then 4 else 0):=by
    by_cases h:j∈S
    · simp [h,bound j]
    · have h':¬2≤caps j:=by simpa [S] using h
      simp [h];omega
  calc
    _ ≤ ∑j:Fin w, (1+(if j∈S then 4 else 0)) := sum_le_sum (fun j _=>rank j)
    _ = w+4*longCount caps:=by
      have F:(∑j:Fin w,if j∈S then (4:ℕ) else 0)=∑j∈S,(4:ℕ):=by
        rw [←Finset.sum_filter]
        congr 1;ext j;simp
      rw [sum_add_distrib,F]
      simp [longCount,S,Nat.mul_comm]

/-- At the three exceptional candidate radii, all actual first-cut Hall
bounds pass except the explicitly described rectangle/short-tail profiles. -/
theorem last_narrow_first_cut {r w y:ℕ}(caps:Fin w→ℕ)
    (rr:r=15∨r=16∨r=17)(yp:0<y)(y5:y≤5)(fit:r≤w)
    (pos:∀j,0<caps j)(bound:∀j,caps j≤5)
    (mono:∀i j:Fin w,i<j→caps j≤caps i)
    (area:5+y+(∑j,caps j)=55+2*r)
    (g15:r=15→18≤w+2)(g17:r=17→19≤w+2 ∧ (w+2=19→longCount caps≠16)):
    (if r=17 then 19 else 18)≤1+1+(∑j:Fin w,min 1 (caps j-slimShort r j)):=by
  have ar:=long_area_upper caps bound
  have wbound:55+2*r≤w+10+4*longCount caps:=by omega
  by_cases all:∀j:Fin w,j.val<r→2≤caps j
  · rw [residual_count_of_no_short_one caps pos all]
    rcases rr with h|h|h <;> subst r <;> simp at g15 g17 ⊢ <;> omega
  · push Not at all
    obtain ⟨i,ir,il⟩:=all
    have oi:caps i=1:=by have P:=pos i;omega
    obtain ⟨he,hc⟩:=residual_count_of_short_one caps pos fit mono ⟨i,ir,oi⟩
    rw [he]
    rcases rr with h|h|h <;> subst r <;> simp at g15 g17 ⊢ <;> omega

#print axioms last_narrow_first_cut
end
end KiwiLean.S0047.ColumnLR
