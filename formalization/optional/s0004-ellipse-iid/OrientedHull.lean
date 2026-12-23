import IIDDisintegration
import Mathlib.Order.CountableDenseLinearOrder

/-! A finite sorted planar sample is in true convex position iff, at each
abscissa, all bracketing triples have the same strict orientation. No hull
algorithm, upper-hull witness, or separation oracle is assumed. The finite
bracketing test subsequently identifies the actual selected concave chains. -/
namespace KiwiLean.S0004.IID
open Set MeasureTheory Function
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ}

def turn (x y : Fin n→ℝ) (i j k : Fin n) : ℝ :=
  (x k-x i)*y j-(x k-x j)*y i-(x j-x i)*y k
def UpperAt (x y : Fin n→ℝ) (j : Fin n) : Prop :=
  ∀ i k, i<j → j<k → 0<turn x y i j k
def NoThree (x y : Fin n→ℝ) : Prop := ∀ i j k, i<j → j<k → turn x y i j k≠0

lemma turn_smul (x y : Fin n→ℝ) (a : ℝ) (i j k : Fin n) :
    turn x (a • y) i j k = a*turn x y i j k := by simp [turn]; ring
lemma turn_neg (x y : Fin n→ℝ) (i j k : Fin n) :
    turn x (-y) i j k = -(turn x y i j k) := by simp [turn]; ring
lemma turn_sub_affine (x y : Fin n→ℝ) (a b : ℝ) (i j k : Fin n) :
    turn x (fun h => y h-(a*x h+b)) i j k = turn x y i j k := by unfold turn; ring

private def slope (x y : Fin n→ℝ) (i j : Fin n) : ℝ := (y j-y i)/(x j-x i)
private def chord (x y : Fin n→ℝ) (i j k : Fin n) : ℝ :=
  ((x k-x j)*y i+(x j-x i)*y k)/(x k-x i)

private lemma chord_point_mem {C : Set Plane} (hC : Convex ℝ C)
    (x y : Fin n→ℝ) (hx : StrictMono x) {i j k : Fin n} (hi : i<j) (hk : j<k)
    (p : (x i,y i)∈C) (q : (x k,y k)∈C) : (x j,chord x y i j k)∈C := by
  let a := (x k-x j)/(x k-x i)
  let b := (x j-x i)/(x k-x i)
  have D := sub_pos.mpr (hx (hi.trans hk))
  have A : 0≤a := div_nonneg (sub_pos.mpr (hx hk)).le D.le
  have B : 0≤b := div_nonneg (sub_pos.mpr (hx hi)).le D.le
  have S : a+b=1 := by dsimp [a,b]; field_simp [D.ne']; ring
  have H := hC p q A B S
  convert H using 1
  apply Prod.ext
  · change x j = a*x i+b*x k
    dsimp [a,b]; field_simp [D.ne']; ring
  · change chord x y i j k = a*y i+b*y k
    dsimp [a,b,chord]; ring

private lemma vertical_mem {C : Set Plane} (hC : Convex ℝ C) {t l m r : ℝ}
    (hl : (t,l)∈C) (hr : (t,r)∈C) (hlm : l<m) (hmr : m<r) : (t,m)∈C := by
  let a := (r-m)/(r-l)
  let b := (m-l)/(r-l)
  have D := sub_pos.mpr (hlm.trans hmr)
  have A : 0≤a := div_nonneg (sub_pos.mpr hmr).le D.le
  have B : 0≤b := div_nonneg (sub_pos.mpr hlm).le D.le
  have S : a+b=1 := by dsimp [a,b]; field_simp [D.ne']; ring
  have H := hC hl hr A B S
  convert H using 1
  apply Prod.ext
  · change t=a*t+b*t; rw [← add_mul,S,one_mul]
  · change m=a*l+b*r; dsimp [a,b]; field_simp [D.ne']; ring

/-- At each upper knot the interval of strict supporting slopes is nonempty,
including endpoints where one of the two comparison sets is empty. -/
private lemma supporting_slope (x y : Fin n→ℝ) (hx : StrictMono x) (j : Fin n)
    (h : UpperAt x y j) : ∃ c : ℝ, ∀ i, i≠j → y i-c*x i < y j-c*x j := by
  classical
  let R := (Finset.univ.filter (fun k : Fin n=>j<k)).image (slope x y j)
  let L := (Finset.univ.filter (fun i : Fin n=>i<j)).image (fun i=>slope x y i j)
  have H (r) (hr : r∈R) (l) (hl : l∈L) : r<l := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hl
    have hik := (Finset.mem_filter.mp hi).2
    have hjk := (Finset.mem_filter.mp hk).2
    have T := h i k hik hjk
    dsimp [slope]
    rw [div_lt_div_iff₀ (sub_pos.mpr (hx hjk)) (sub_pos.mpr (hx hik))]
    dsimp [turn] at T; nlinarith only [T]
  obtain ⟨c,hR,hL⟩ := Order.exists_between_finsets R L H
  use c
  intro i hi
  rcases lt_or_gt_of_ne hi with hi | hi
  · have Hc := hL _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    have Hc' := (lt_div_iff₀ (sub_pos.mpr (hx hi))).mp Hc
    nlinarith only [Hc']
  · have Hc := hR _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩)
    have Hc' := (div_lt_iff₀ (sub_pos.mpr (hx hi))).mp Hc
    nlinarith only [Hc']

private lemma excludes_hull (x y : Fin n→ℝ) (hx : StrictMono x) (j : Fin n) (a : ℝ)
    (h : UpperAt x (a • y) j) :
    (x j,y j)∉convexHull ℝ (range (fun k : {k // k≠j} => (x k.val,y k.val))) := by
  obtain ⟨c,hc⟩ := supporting_slope x _ hx j h
  let F : Plane→ₗ[ℝ]ℝ := a • LinearMap.snd ℝ ℝ ℝ - c • LinearMap.fst ℝ ℝ ℝ
  have inc : range (fun k : {k // k≠j} => (x k.val,y k.val)) ⊆ {p | F p < F (x j,y j)} := by
    rintro _ ⟨k,rfl⟩; exact hc k.val k.property
  have sub := convexHull_min inc (convex_halfSpace_lt (f:=F) ⟨F.map_add,F.map_smul⟩ _)
  exact fun hp => lt_irrefl (F (x j,y j)) (sub hp)

/-- Literal convex independence of all n sampled points is characterized by
a finite list of oriented triples. Both implications are geometric proofs. -/
theorem convexIndependent_iff_sides (x y : Fin n→ℝ) (hx : StrictMono x) (hg : NoThree x y) :
    ConvexIndependent ℝ (fun i => (x i,y i)) ↔ ∀ j, UpperAt x y j ∨ UpperAt x (-y) j := by
  rw [convexIndependent_iff_omit]
  constructor
  · intro hn j
    by_contra hb
    push Not at hb
    obtain ⟨i,k,hi,hk,ha⟩ : ∃ i k, ∃ (_ : i<j) (_ : j<k), turn x y i j k≤0 := by
      simpa only [UpperAt,not_forall,Classical.not_imp,not_lt] using hb.1
    obtain ⟨l,r,hl,hr,hd⟩ : ∃ l r, ∃ (_ : l<j) (_ : j<r), turn x (-y) l j r≤0 := by
      simpa only [UpperAt,not_forall,Classical.not_imp,not_lt] using hb.2
    rw [turn_neg] at hd
    have hp : turn x y i j k<0 := lt_of_le_of_ne ha (hg i j k hi hk)
    have hq : 0<turn x y l j r := lt_of_le_of_ne (by linarith) (hg l j r hl hr).symm
    let C := convexHull ℝ (range (fun k : {k // k≠j} => (x k.val,y k.val)))
    have hC : Convex ℝ C := convex_convexHull _ _
    have mem (i : Fin n) (hi : i≠j) : (x i,y i)∈C :=
      subset_convexHull ℝ _ ⟨⟨i,hi⟩,rfl⟩
    have hA := chord_point_mem hC x y hx hi hk (mem i hi.ne) (mem k hk.ne')
    have hB := chord_point_mem hC x y hx hl hr (mem l hl.ne) (mem r hr.ne')
    apply hn j
    apply vertical_mem hC hB hA
    · dsimp [chord]; rw [div_lt_iff₀ (sub_pos.mpr (hx (hl.trans hr)))]
      dsimp [turn] at hq; nlinarith only [hq]
    · dsimp [chord]; rw [lt_div_iff₀ (sub_pos.mpr (hx (hi.trans hk)))]
      dsimp [turn] at hp; nlinarith only [hp]
  · intro H j
    rcases H j with h | h
    · exact excludes_hull x y hx j 1 (by simpa using h)
    · exact excludes_hull x y hx j (-1) (by simpa using h)

variable {m : ℕ}

/-- The two fixed extreme heights are zero after subtracting their joining
line; these are not random interior coordinates. -/
def midSite (i : Fin m) : Fin (m+2) := ⟨i.val+1,by omega⟩
def pad (y : Fin m→ℝ) (j : Fin (m+2)) : ℝ :=
  if h : 0<j.val ∧ j.val<m+1 then y ⟨j.val-1,by omega⟩ else 0
@[simp] lemma pad_first (y : Fin m→ℝ) : pad y 0=0 := by simp [pad]
@[simp] lemma pad_last (y : Fin m→ℝ) : pad y (Fin.last (m+1))=0 := by simp [pad]
@[simp] lemma pad_mid (y : Fin m→ℝ) (i : Fin m) : pad y (midSite i)=y i := by
  simp [pad,midSite,show i.val+1<m+1 by omega]

private def padLinear (m : ℕ) : (Fin m→ℝ) →ₗ[ℝ] (Fin (m+2)→ℝ) where
  toFun := pad
  map_add' f g := by
    funext j; by_cases h : 0<j.val ∧ j.val<m+1
    · simp only [Pi.add_apply,pad,dite_eq_left h]
    · simp only [Pi.add_apply,pad,dite_eq_right h,add_zero]
  map_smul' a f := by
    funext j; by_cases h : 0<j.val ∧ j.val<m+1
    · simp only [Pi.smul_apply,pad,dite_eq_left h,RingHom.id_apply]
    · simp only [Pi.smul_apply,pad,dite_eq_right h,smul_zero]

private lemma pad_single_ne (u : Fin m) (j : Fin (m+2)) (h : j≠midSite u) :
    pad (Pi.single u (1:ℝ)) j=0 := by
  unfold pad; split
  · rename_i hj
    have hne : (⟨j.val-1,by omega⟩ : Fin m)≠u := by
      intro hh; apply h; apply Fin.ext; have H := congrArg Fin.val hh
      change j.val-1=u.val at H; change j.val=u.val+1; omega
    exact Pi.single_eq_of_ne (M:=fun _ : Fin m=>ℝ) hne 1
  · rfl

/-- Even after conditioning on BOTH extreme heights, every collinear
triple of the flattened configuration is a proper linear hyperplane
of the m interior-height coordinates (the middle coefficient is nonzero). -/
theorem ae_noThree_fixed_ends (x : Fin (m+2)→ℝ) (hx : StrictMono x) :
    ∀ᵐ y : Fin m→ℝ ∂volume, NoThree x (pad y) := by
  classical
  change ∀ᵐ y : Fin m→ℝ ∂volume, ∀ i j k, i<j → j<k → turn x (pad y) i j k≠0
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro k
  by_cases hi : i<j <;> by_cases hk : j<k
  · have hi' : i.val<j.val := hi
    have hk' : j.val<k.val := hk
    let u : Fin m := ⟨j.val-1,by omega⟩
    have eu : j=midSite u := Fin.ext (by dsimp [midSite,u]; omega)
    let T : (Fin m→ℝ) →ₗ[ℝ] ℝ :=
      (((x k-x i) • LinearMap.proj j - (x k-x j) • LinearMap.proj i -
        (x j-x i) • LinearMap.proj k) : (Fin (m+2)→ℝ) →ₗ[ℝ] ℝ).comp (padLinear m)
    have ht : T.ker≠⊤ := by
      intro hh
      have hm : (Pi.single u (1:ℝ) : Fin m→ℝ) ∈ T.ker := hh.symm ▸ Submodule.mem_top
      change (x k-x i)*pad (Pi.single u 1) j-(x k-x j)*pad (Pi.single u 1) i-
        (x j-x i)*pad (Pi.single u 1) k=0 at hm
      rw [pad_single_ne u i (by rw [← eu]; exact hi.ne),pad_single_ne u k (by rw [← eu]; exact hk.ne'),
        eu,pad_mid,Pi.single_eq_same,mul_one,mul_zero,mul_zero,sub_zero,sub_zero] at hm
      exact (sub_ne_zero.mpr (hx (hi.trans hk)).ne') hm
    have hv : ∀ᵐ y : Fin m→ℝ ∂volume, turn x (pad y) i j k≠0 := by
      rw [ae_iff]
      simp only [not_not]
      have eq : {y : Fin m→ℝ | turn x (pad y) i j k=0} = (T.ker : Set (Fin m→ℝ)) := by ext y; rfl
      rw [eq]; exact Measure.addHaar_submodule volume T.ker ht
    exact hv.mono fun _ hy _ _ => hy
  · exact .of_forall fun _ _ H => (hk H).elim
  · exact .of_forall fun _ H _ => (hi H).elim
  · exact .of_forall fun _ H _ => (hi H).elim

#print axioms convexIndependent_iff_sides
#print axioms ae_noThree_fixed_ends
end
end KiwiLean.S0004.IID
