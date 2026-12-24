import KiwiLean.R404.TriangularEuclideanDisk

/-! # Counting sites in a thin circular band

Long rows are counted only in a sector where the horizontal
derivative of the squared radius is at least the inner radius.
The four signed coordinate sectors cover the band. This gives
the O(radius × thickness) bound for outer Russo bands without
changing the Euclidean cutoff into a max-norm cutoff. -/

namespace KiwiLean.R404.Triangular

open Set
open scoped BigOperators Classical
noncomputable section

def circularBand (r w : ℝ) : Set Site :=
  {z | r≤euclideanRadius z ∧ euclideanRadius z≤r+w}

def eastCircularBand (r w : ℝ) : Set Site :=
  circularBand r w ∩ {z | r≤2*(z.1:ℝ)+(z.2:ℝ)}

theorem finite_circularBand (r w : ℝ) : (circularBand r w).Finite :=
  (finite_euclideanDisk (r+w+1)).subset fun _ h => lt_of_le_of_lt h.2 (by linarith)

theorem circular_east_fiber_span {r w : ℝ} (rp : 0<r) (wn : 0≤w) (wr : w≤r)
    {u v j : ℤ} (le : u≤v)
    (hu : (u,j)∈eastCircularBand r w) (hv : (v,j)∈eastCircularBand r w) :
    (v:ℝ)-(u:ℝ)≤3*w := by
  have U : r≤euclideanRadius (u,j) := hu.1.1
  have V : euclideanRadius (v,j)≤r+w := hv.1.2
  have qU : r^2≤euclideanRadius (u,j)^2 := pow_le_pow_left₀ rp.le U _
  have qV : euclideanRadius (v,j)^2≤(r+w)^2 := pow_le_pow_left₀ (norm_nonneg _) V _
  have lo : r≤(u:ℝ)+(v:ℝ)+(j:ℝ) := by
    have a : r≤2*(u:ℝ)+(j:ℝ) := hu.2
    have b : r≤2*(v:ℝ)+(j:ℝ) := hv.2
    linarith only [a,b]
  have subn : 0≤(v:ℝ)-(u:ℝ) := sub_nonneg.mpr (by exact_mod_cast le)
  have he : euclideanRadius (v,j)^2-euclideanRadius (u,j)^2 =
      ((v:ℝ)-(u:ℝ))*((u:ℝ)+(v:ℝ)+(j:ℝ)) := by
    rw [euclideanRadius_sq,euclideanRadius_sq]
    change (v:ℝ)^2+(v:ℝ)*(j:ℝ)+(j:ℝ)^2-((u:ℝ)^2+(u:ℝ)*(j:ℝ)+(j:ℝ)^2)=_
    ring
  have low := mul_le_mul_of_nonneg_left lo subn
  have up : euclideanRadius (v,j)^2-euclideanRadius (u,j)^2≤3*w*r := by
    have ww := mul_le_mul_of_nonneg_left wr wn
    nlinarith only [qU,qV,ww]
  have both : ((v:ℝ)-(u:ℝ))*r≤(3*w)*r := low.trans (he ▸ up)
  exact (mul_le_mul_iff_of_pos_right rp).mp both

theorem eastCircularBand_ncard_le {r w : ℝ} (rp : 0<r) (wn : 0≤w) (wr : w≤r) :
    (eastCircularBand r w).ncard≤(2*⌈4*r⌉₊+1)*(⌈3*w⌉₊+1) := by
  let c : ℕ := ⌈4*r⌉₊
  let d : ℕ := ⌈3*w⌉₊
  have fin : (eastCircularBand r w).Finite := (finite_circularBand r w).subset inter_subset_left
  let F := fin.toFinset
  have memF (z : Site) : z∈F ↔ z∈eastCircularBand r w := Set.Finite.mem_toFinset _
  let Y : Finset ℤ := Finset.Icc (-(c:ℤ)) (c:ℤ)
  have hy (z : Site) (hz : z∈F) : z.2∈Y := by
    have v := latticeRadius_le_twice_euclidean z
    have hi : euclideanRadius z≤r+w := ((memF z).mp hz).1.2
    have hceil : 4*r≤(c:ℝ) := Nat.le_ceil _
    have bound : (siteRadius z:ℝ)≤(c:ℝ) := by linarith only [v,hi,hceil,wr]
    have bound' : siteRadius z≤c := by exact_mod_cast bound
    have hi' : z.2.natAbs≤c := (le_max_right _ _).trans bound'
    apply Finset.mem_Icc.mpr
    exact ⟨by omega,by omega⟩
  have fiber (j : ℤ) : (F.filter fun z => z.2=j).card≤d+1 := by
    let V := F.filter fun z => z.2=j
    let X := V.image Prod.fst
    have eq : X.card=V.card := Finset.card_image_of_injOn (by
      intro a ha b hb he
      have ea := (Finset.mem_filter.mp (show a∈V from ha)).2
      have eb := (Finset.mem_filter.mp (show b∈V from hb)).2
      exact Prod.ext he (ea.trans eb.symm))
    rw [← eq]
    by_cases non : X.Nonempty
    · let m := X.min' non
      have hm : m∈X := X.min'_mem non
      have tag (a : ℤ) (ha : a∈X) : (a,j)∈eastCircularBand r w := by
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hf,hs⟩ := Finset.mem_filter.mp hz
        exact (show (z.1,j)=z from Prod.ext rfl hs.symm) ▸ (memF z).mp hf
      have sub : X⊆Finset.Icc m (m+d) := by
        intro a ha
        have le : m≤a := X.min'_le a ha
        have span := circular_east_fiber_span rp wn wr le (tag _ hm) (tag _ ha)
        have cap : 3*w≤(d:ℝ) := Nat.le_ceil _
        have h : a-m≤(d:ℤ) := by
          exact_mod_cast span.trans cap
        exact Finset.mem_Icc.mpr ⟨le,by omega⟩
      exact (Finset.card_le_card sub).trans (by rw [Int.card_Icc];omega)
    · rw [Finset.not_nonempty_iff_eq_empty.mp non,Finset.card_empty]
      exact Nat.zero_le _
  have sum : F.card = ∑ j ∈ Y, (F.filter fun z => z.2=j).card := by
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] using
      (Finset.sum_fiberwise_of_maps_to' hy (fun _ => (1:ℕ))).symm
  rw [Set.ncard_eq_toFinset_card _ fin]
  change F.card≤(2*c+1)*(d+1)
  rw [sum]
  calc
    _ ≤ ∑ j∈Y, (d+1) := Finset.sum_le_sum (fun j _ => fiber j)
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,show Y.card=2*c+1 by dsimp [Y];rw [Int.card_Icc];omega]

theorem euclideanRadius_swap_site (s : Site) : euclideanRadius (s.2,s.1)=euclideanRadius s := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change euclideanRadius (s.2,s.1)^2=euclideanRadius s^2
  rw [euclideanRadius_sq,euclideanRadius_sq]
  change (s.2:ℝ)^2+(s.2:ℝ)*(s.1:ℝ)+(s.1:ℝ)^2=_
  ring

theorem euclideanRadius_neg_site (s : Site) : euclideanRadius (-s)=euclideanRadius s := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change euclideanRadius (-s)^2=euclideanRadius s^2
  rw [euclideanRadius_sq,euclideanRadius_sq]
  simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
  ring

theorem circularBand_ncard_le {r w : ℝ} (rp : 0<r) (wn : 0≤w) (wr : w≤r) :
    (circularBand r w).ncard≤4*((2*⌈4*r⌉₊+1)*(⌈3*w⌉₊+1)) := by
  let E := eastCircularBand r w
  let neg (x : Site) := -x
  let swap (x : Site) : Site := (x.2,x.1)
  let both := neg ∘ swap
  have Efin : E.Finite := (finite_circularBand r w).subset inter_subset_left
  have nInj : Function.Injective neg := neg_injective
  have sInj : Function.Injective swap := fun a b eq => Prod.ext (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  have cover : circularBand r w ⊆ ((E ∪ neg '' E) ∪ swap '' E) ∪ both '' E := by
    intro x h
    let u : ℝ := x.1
    let v : ℝ := x.2
    have Q : euclideanRadius x^2=u^2+u*v+v^2 := euclideanRadius_sq x
    have r2 : r^2≤euclideanRadius x^2 := pow_le_pow_left₀ rp.le h.1 _
    have sides : r≤2*u+v ∨ r≤-(2*u+v) ∨ r≤2*v+u ∨ r≤-(2*v+u) := by
      by_contra! h
      have a : |2*u+v| < r := abs_lt.mpr ⟨by linarith [h.2.1],h.1⟩
      have b : |2*v+u| < r := abs_lt.mpr ⟨by linarith [h.2.2.2],h.2.2.1⟩
      have a' : (2*u+v)^2 < r^2 := by rw [← sq_abs (2*u+v)]; exact pow_lt_pow_left₀ a (abs_nonneg _) two_ne_zero
      have b' : (2*v+u)^2 < r^2 := by rw [← sq_abs (2*v+u)]; exact pow_lt_pow_left₀ b (abs_nonneg _) two_ne_zero
      nlinarith only [Q,r2,a',b',sq_nonneg (u+v)]
    rcases sides with e|w'|n|s
    · exact Or.inl (Or.inl (Or.inl ⟨h,e⟩))
    · have nb : -x∈circularBand r w := by
        simpa only [circularBand,mem_ofPred_eq,euclideanRadius_neg_site] using h
      exact Or.inl (Or.inl (Or.inr ⟨-x,⟨nb,by
        change r≤2*((-x).1:ℝ)+((-x).2:ℝ)
        simp only [Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
        change r≤2*(-u)+(-v)
        linarith only [w']⟩,neg_neg _⟩))
    · have nb : swap x∈circularBand r w := by
        simpa only [swap,circularBand,mem_ofPred_eq,euclideanRadius_swap_site] using h
      exact Or.inl (Or.inr ⟨swap x,⟨nb,n⟩,rfl⟩)
    · have nb : both x∈circularBand r w := by
        simpa only [both,Function.comp_apply,neg,swap,circularBand,mem_ofPred_eq,
          euclideanRadius_neg_site,euclideanRadius_swap_site] using h
      refine Or.inr ⟨both x,⟨nb,?_⟩,?_⟩
      · change r≤2*((both x).1:ℝ)+((both x).2:ℝ)
        simp only [both,Function.comp_apply,neg,swap,Prod.fst_neg,Prod.snd_neg,Int.cast_neg]
        change r≤2*(-v)+(-u)
        linarith only [s]
      · change -( (-x.1,-x.2) : Site)=x
        exact neg_neg _
  have fin := ((Efin.union (Efin.image neg)).union (Efin.image swap)).union (Efin.image both)
  have h1 := Set.ncard_union_le E (neg '' E)
  have h2 := Set.ncard_union_le (E∪neg '' E) (swap '' E)
  have h3 := Set.ncard_union_le ((E∪neg '' E)∪swap '' E) (both '' E)
  rw [Set.ncard_image_of_injective E nInj] at h1
  rw [Set.ncard_image_of_injective E sInj] at h2
  rw [Set.ncard_image_of_injective E (nInj.comp sInj)] at h3
  have hm := Set.ncard_le_ncard cover fin
  have he := eastCircularBand_ncard_le rp wn wr
  change E.ncard≤_ at he
  omega

theorem circularBand_ncard_real_le {r w : ℝ} (rp : 1≤r) (wp : 1≤w) (wr : w≤r) :
    ((circularBand r w).ncard:ℝ)≤220*r*w := by
  have h := circularBand_ncard_le (by linarith : 0<r) (by linarith : 0≤w) wr
  have he : ((circularBand r w).ncard:ℝ)≤4*((2*(⌈4*r⌉₊:ℝ)+1)*((⌈3*w⌉₊:ℝ)+1)) := by
    exact_mod_cast h
  have a : 2*(⌈4*r⌉₊:ℝ)+1≤11*r := by
    have h := Nat.ceil_lt_add_one (by linarith : 0≤4*r)
    linarith only [h,rp]
  have b : (⌈3*w⌉₊:ℝ)+1≤5*w := by
    have h := Nat.ceil_lt_add_one (by linarith : 0≤3*w)
    linarith only [h,wp]
  have mul := mul_le_mul a b (by positivity) (by positivity : 0≤11*r)
  nlinarith only [he,mul]

#print axioms circularBand_ncard_real_le

end
end KiwiLean.R404.Triangular

