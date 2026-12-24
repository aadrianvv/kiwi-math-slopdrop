import KiwiLean.R404.GateJointPivot
import KiwiLean.R404.TriangularCylinderHarris

/-! An open horizontal pivotal with two disjoint continuations to the
right cannot occur in two disjoint boxes. Stop an open crossing at
whichever of the two pivotals it visits first. One of the two continuations
from that box then avoids the other pivotal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Five
open Set MeasureTheory Function RectPivotal KiwiLean.R398.Arm
open scoped Classical

def twin (n : ℕ) (z : Site) (H : ℕ) : Set Config :=
  {ω | ∃ x ∈ boxAround z H, ω x = true ∧ pivotalRect n n x ω ∧
    ∃ (U V : Set Site) (a b p q : Site),
      U ⊆ openSites ω ∩ axisRectangle 0 0 n n ∧ V ⊆ openSites ω ∩ axisRectangle 0 0 n n ∧
      Disjoint U V ∧ Walk (openSites ω ∩ boxAround z H) x a ∧
      Walk (openSites ω ∩ boxAround z H) x b ∧ Walk U a p ∧ Walk V b q ∧
      p.1 = (n:ℤ) ∧ q.1 = (n:ℤ)}

variable {n H : ℕ} {x y z u : Site} {ω : Config}

theorem twin_measurable (n : ℕ) (z : Site) (H : ℕ) : MeasurableSet (twin n z H) := by
  let D := axisRectangle 0 0 n n
  let S := boxAround z H
  have move {ω ν : Config} (he : EqOn ω ν (S ∪ D)) (hit : ω ∈ twin n z H) :
      ν ∈ twin n z H := by
    obtain ⟨x,hx,op,piv,U,V,a,b,p,q,left,right,dis,xa,xb,ap,bq,ep,eq⟩ := hit
    have read (c : Bool) : update ω x c ∈ horizontalRect 0 0 n n ↔
        update ν x c ∈ horizontalRect 0 0 n n := by
      apply rect_reads
      intro w hw
      by_cases e : w = x
      · simp [e]
      rw [update_of_ne e,update_of_ne e,he (Or.inr hw)]
    have sub : openSites ω ∩ S ⊆ openSites ν ∩ S :=
      fun _ h => ⟨(he (Or.inl h.2)).symm.trans h.1,h.2⟩
    have big : openSites ω ∩ D ⊆ openSites ν ∩ D :=
      fun _ h => ⟨(he (Or.inr h.2)).symm.trans h.1,h.2⟩
    exact ⟨x,hx,(he (Or.inl hx)).symm.trans op,⟨(read true).mp piv.1,mt (read false).mpr piv.2⟩,
      U,V,a,b,p,q,left.trans big,right.trans big,dis,xa.mono sub,xb.mono sub,ap,bq,ep,eq⟩
  have loc : ReadsColors (S ∪ D) (twin n z H) := fun {_ _} h => ⟨move h,move h.symm⟩
  exact loc.measurableSet ((finite_boxAround ..).union (axisRectangle_finite ..))

private def bypass (n : ℕ) (x y : Site) (ω : Config) :=
  ∃ p : Site, p.1 = (n:ℤ) ∧ Walk (openSites (update ω y false) ∩ axisRectangle 0 0 n n) x p

private theorem avoid {U : Set Site} (sub : U ⊆ openSites ω ∩ axisRectangle 0 0 n n)
    (miss : y ∉ U) : U ⊆ openSites (update ω y false) ∩ axisRectangle 0 0 n n := by
  intro w hw
  have ne : w ≠ y := by rintro rfl; contradiction
  exact ⟨(update_of_ne ne _ _).trans (sub hw).1,(sub hw).2⟩

private theorem escape (inside : boxAround z H ⊆ axisRectangle 0 0 n n)
    (t : ω ∈ twin n z H) :
    ∃ x ∈ boxAround z H, ω x = true ∧ pivotalRect n n x ω ∧
      ∀ y ∉ boxAround z H, bypass n x y ω := by
  obtain ⟨x,hx,op,piv,U,V,a,b,p,q,left,right,dis,xa,xb,ap,bq,ep,eq⟩ := t
  refine ⟨x,hx,op,piv,?_⟩
  intro y miss
  have sub := avoid (ω:=ω) (inter_subset_inter (Subset.refl (openSites ω)) inside)
    (show y ∉ openSites ω ∩ boxAround z H from fun h => miss h.2)
  by_cases hu : y ∈ U
  · have hv : y ∉ V := fun h => disjoint_left.mp dis hu h
    exact ⟨q,eq,(xb.mono sub).trans (bq.mono (avoid right hv))⟩
  exact ⟨p,ep,(xa.mono sub).trans (ap.mono (avoid left hu))⟩

theorem twin_disjoint (ix : boxAround z H ⊆ axisRectangle 0 0 n n)
    (iy : boxAround u H ⊆ axisRectangle 0 0 n n)
    (off : Disjoint (boxAround z H) (boxAround u H)) :
    Disjoint (twin n z H) (twin n u H) := by
  apply disjoint_left.mpr
  intro ω h k
  obtain ⟨x,hx,op,px,ex⟩ := escape ix h
  obtain ⟨y,hy,_,py,ey⟩ := escape iy k
  obtain ⟨p,ep,right⟩ := ex y (fun h => disjoint_left.mp off h hy)
  obtain ⟨q,eq,other⟩ := ey x (fun h => disjoint_left.mp off hx h)
  have path := px.1
  rw [← op,update_eq_self] at path
  obtain ⟨l,r,hl,hr,w⟩ := path
  let D := openSites ω ∩ axisRectangle 0 0 n n
  have noX (a : Walk (openSites (update ω y false) ∩ axisRectangle 0 0 n n) l x) : False :=
    py.2 ⟨l,p,hl,by simpa using ep,a.trans right⟩
  have noY (a : Walk (openSites (update ω x false) ∩ axisRectangle 0 0 n n) l y) : False :=
    px.2 ⟨l,q,hl,by simpa using eq,a.trans other⟩
  have notX : l ≠ x := by rintro rfl; exact noX (Walk.refl right.1)
  have notY : l ≠ y := by rintro rfl; exact noY (Walk.refl other.1)
  have ax := avoid (ω:=ω) (n:=n) (U:=D ∩ ({x,y} : Set Site)ᶜ) inter_subset_left
    (show x ∉ D ∩ ({x,y} : Set Site)ᶜ by simp)
  have ay := avoid (ω:=ω) (n:=n) (U:=D ∩ ({x,y} : Set Site)ᶜ) inter_subset_left
    (show y ∉ D ∩ ({x,y} : Set Site)ᶜ by simp)
  rcases w.stay_or_first_exit (D:=({x,y} : Set Site)ᶜ) (by simp [notX,notY]) with all|⟨_,v,b,e,_,hv⟩
  · exact px.2 ⟨l,r,hl,hr,all.mono ax⟩
  have hv : v = x ∨ v = y := by simpa only [mem_compl_iff,not_not,mem_insert_iff,mem_singleton_iff] using hv
  rcases hv with rfl|rfl
  · exact noX ((b.mono ay).tail e right.1)
  · exact noY ((b.mono ax).tail e other.1)


theorem twin_count : ∃ C : ℝ, 0 < C ∧ ∀ Q s : ℕ, 1 ≤ s → 64*s ≤ Q →
    ∃ z : Site, (8*(Q:ℤ) ≤ z.1 ∧ z.1 ≤ 9*(Q:ℤ)) ∧ (8*(Q:ℤ) ≤ z.2 ∧ z.2 ≤ 9*(Q:ℤ)) ∧
      (siteLaw critical).real (twin (16*Q) z (32*s)) ≤ C*((s:ℝ)/Q)^2 := by
  refine ⟨65^2,by norm_num,?_⟩
  intro Q s sp size
  let m := Q/(65*s)+1
  let g (i : Fin m) : ℤ := 8*(Q:ℤ) + (65*s:ℕ)*i.val
  let z (i : Fin m × Fin m) : Site := (g i.1,g i.2)
  have bd (i : Fin m) : 8*(Q:ℤ) ≤ g i ∧ g i ≤ 9*(Q:ℤ) := by
    have le : i.val ≤ Q/(65*s) := Nat.le_of_lt_succ i.isLt
    have up := (Nat.mul_le_mul_left (65*s) le).trans (Nat.mul_div_le Q (65*s))
    unfold g
    rw [← Nat.cast_mul]
    omega
  have inside (i) : boxAround (z i) (32*s) ⊆ axisRectangle 0 0 (16*Q) (16*Q) := by
    intro w hw
    have a := bd i.1
    have b := bd i.2
    simp only [boxAround,mem_ofPred_eq,latticeDist,z,siteRadius,Prod.fst_sub,Prod.snd_sub] at hw
    simp only [axisRectangle,mem_prod,mem_Icc]; omega
  have close {i j : Fin m} (h : g j ≤ g i + 64*(s:ℤ)) : j ≤ i := by
    by_contra! e
    have up := Nat.mul_le_mul_left (65*s) (show i.val+1 ≤ j.val from e)
    rw [mul_add,mul_one] at up
    unfold g at h
    rw [← Nat.cast_mul,← Nat.cast_mul] at h
    omega
  let E (i) := twin (16*Q) (z i) (32*s)
  have off : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j ne
    apply twin_disjoint (inside i) (inside j)
    apply disjoint_left.mpr
    intro w hx hy
    simp only [boxAround,mem_ofPred_eq,latticeDist,z,siteRadius,Prod.fst_sub,Prod.snd_sub] at hx hy
    exact ne (Prod.ext (le_antisymm (close (by omega)) (close (by omega)))
      (le_antisymm (close (by omega)) (close (by omega))))
  have sum : ∑ i, (siteLaw critical).real (E i) ≤ 1 := by
    rw [← measureReal_iUnion_fintype (f:=E) off (fun _ => twin_measurable ..)]
    exact measureReal_le_one
  have mp : 0 < m := Nat.succ_pos _
  let : Nonempty (Fin m × Fin m) := ⟨⟨⟨0,mp⟩,⟨0,mp⟩⟩⟩
  by_contra! h
  have gt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α:=Fin m × Fin m))
    (fun i _ => h (z i) (bd i.1) (bd i.2))
  have small := gt.trans_le sum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul] at small
  have bound : Q < m*(65*s) := (Nat.div_lt_iff_lt_mul (by omega : 0 < 65*s)).mp (Nat.lt_succ_self _)
  have b : (Q:ℝ) ≤ m*(65*(s:ℝ)) := by exact_mod_cast bound.le
  have qp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (by omega)
  apply (not_lt.mpr (show (1:ℝ) ≤ _ from ?_)) small
  rw [← sq,← mul_pow,← mul_pow,← mul_div_assoc,← mul_div_assoc]
  apply one_le_pow₀
  rw [one_le_div qp]
  linarith

#print axioms twin_disjoint
#print axioms twin_count
end KiwiLean.R404.Triangular.Five
