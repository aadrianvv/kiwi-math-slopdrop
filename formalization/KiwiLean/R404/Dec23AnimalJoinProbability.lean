import KiwiLean.R404.Dec23AnimalJoinGeometry
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! A true cluster-probability gluing inequality for lattice animals.
The only loss is the m possible roots of the translated right animal.
The likelihood calculation includes p=0 and p=1. -/
noncomputable section
open Set MeasureTheory Function
open scoped Classical ENNReal
namespace KiwiLean.R404.Triangular.AnimalJoin

variable {n m : ℕ}

theorem boundary_subset (a : Animal n) (b : Animal m) :
    animalBoundary (joined a b) ⊆ animalBoundary a.val ∪ shift (offset a b) (animalBoundary b.val) := by
  intro z hz
  obtain ⟨⟨x,hx,xz⟩,outside⟩ := mem_animalBoundary.mp hz
  rcases Finset.mem_union.mp hx with left|right
  · exact Finset.mem_union_left _ <| mem_animalBoundary.mpr
      ⟨⟨x,left,xz⟩,fun h => outside (Finset.mem_union_left _ h)⟩
  · obtain ⟨v,hv,rfl⟩ := mem_shift.mp right
    let d:=offset a b
    have e : d+(-d+z)=z := add_neg_cancel_left _ _
    have step : adjacent v (-d+z) := (adjacent_add_left_iff d v _).mp (by rwa [e])
    have away : -d+z∉b.val := fun inside => outside (Finset.mem_union_right _ <|
      mem_shift.mpr ⟨-d+z,inside,e⟩)
    exact Finset.mem_union_right _ (mem_shift.mpr ⟨-d+z,mem_animalBoundary.mpr ⟨⟨v,hv,step⟩,away⟩,e⟩)

theorem boundary_card (a : Animal n) (b : Animal m) :
    (animalBoundary (joined a b)).card ≤ (animalBoundary a.val).card+(animalBoundary b.val).card := by
  apply (Finset.card_le_card (boundary_subset a b)).trans
  exact (Finset.card_union_le _ _).trans_eq (congrArg ((animalBoundary a.val).card+·) (shift_card _ _))

def weight (p : Icc (0:ℝ) 1) {n : ℕ} (a : Animal n) : ℝ :=
  (p:ℝ)^n*(1-(p:ℝ))^(animalBoundary a.val).card

theorem nonneg (p : Icc (0:ℝ) 1) {n : ℕ} (a : Animal n) : 0≤weight p a :=
  mul_nonneg (pow_nonneg p.2.1 _) (pow_nonneg (sub_nonneg.mpr p.2.2) _)

theorem weight_le (p : Icc (0:ℝ) 1) (a : Animal n) (b : Animal m) :
    weight p a * weight p b ≤ weight p (animal a b) := by
  have monot := pow_le_pow_of_le_one (sub_nonneg.mpr p.2.2) (sub_le_self 1 p.2.1)
    (boundary_card a b)
  calc weight p a * weight p b =
         (p:ℝ)^(n+m)*(1-(p:ℝ))^((animalBoundary a.val).card+(animalBoundary b.val).card) := by
           simp only [weight,pow_add]; ring
       _ ≤ weight p (animal a b) := mul_le_mul_of_nonneg_left monot (pow_nonneg p.2.1 _)

private theorem sums (p : Icc (0:ℝ) 1) {n : ℕ} (hn : 0<n) :
    HasSum (weight p (n:=n)) (fullVolumeMass p n) := hasSum_animal_size_law p hn

theorem cluster_supermultiplicative (p : Icc (0:ℝ) 1) {n m : ℕ} (hn : 0<n) (hm : 0<m) :
    fullVolumeMass p n * fullVolumeMass p m ≤ (m:ℝ)*fullVolumeMass p (n+m) := by
  let f : Animal n → ℝ := weight p
  let g : Animal m → ℝ := weight p
  let h : Animal (n+m) → ℝ := weight p
  let label : Fin m → ℝ := fun _ => 1
  let F : Animal n × Animal m → ℝ := fun x => f x.1*g x.2
  let H : Animal (n+m) × Fin m → ℝ := fun x => h x.1*label x.2
  have sf := (sums p hn).summable
  have sg := (sums p hm).summable
  have sh := (sums p ((by omega : 0<n+m))).summable
  have so : Summable label := (hasSum_fintype label).summable
  have sF : Summable F := sf.mul_of_nonneg sg (nonneg p) (nonneg p)
  have sH : Summable H := sh.mul_of_nonneg so (nonneg p) (fun _=>zero_le_one)
  have H0 : ∀u,0≤H u := fun u => by simp only [H,label,mul_one]; exact nonneg p _
  have inj := encode_injective (n:=n) (m:=m)
  have comp : Summable (H ∘ encode (n:=n) (m:=m)) := sH.comp_injective inj
  calc fullVolumeMass p n * fullVolumeMass p m
      = ∑' x, F x := by rw [←(sums p hn).tsum_eq,←(sums p hm).tsum_eq];exact sf.tsum_mul_tsum sg sF
    _ ≤ ∑' x, (H ∘ encode) x := sF.tsum_le_tsum (fun x => by
        simpa only [F,f,g,H,h,label,Function.comp_apply,encode,mul_one] using weight_le p x.1 x.2) comp
    _ ≤ ∑' x, H x := tsum_comp_le_tsum_of_inj sH H0 inj
    _ = (∑' u, h u)*(∑' l, label l) := (sh.tsum_mul_tsum so sH).symm
    _ = (m:ℝ)*fullVolumeMass p (n+m) := by
      simp only [h,label,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
        (sums p ((by omega : 0<n+m))).tsum_eq,mul_comm]

#print axioms boundary_card
#print axioms cluster_supermultiplicative
end KiwiLean.R404.Triangular.AnimalJoin
