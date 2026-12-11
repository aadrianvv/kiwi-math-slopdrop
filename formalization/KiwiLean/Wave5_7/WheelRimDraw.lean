import KiwiLean.Wave5_7.WheelSegments

namespace KiwiLean.Wave5_7
open SimpleGraph

def rimZero {d : ℕ} (hd : 0 < d) : Fin (8*d) := ⟨0,by omega⟩
def rimTop {d : ℕ} (hd : 0 < d) : Fin (8*d) := ⟨8*d-2,by omega⟩
def rimLeft {d : ℕ} (hd : 0 < d) : Fin (8*d) := ⟨8*d-1,by omega⟩

theorem rimPoint_zero {d : ℕ} (hd : 0 < d) :
    rimPoint (rimZero hd) = (1,-wheelSpan d) := by
  have H : (rimZero hd).val+1 ≠ 8*d := by change 0+1 ≠ 8*d; omega
  simp only [rimPoint,H,ite_false]
  simp [wheelY,rimZero]

theorem rimPoint_top {d : ℕ} (hd : 0 < d) :
    rimPoint (rimTop hd) = (1,wheelSpan d) := by
  have H : (rimTop hd).val+1 ≠ 8*d := by change 8*d-2+1 ≠ 8*d; omega
  have h : ((8*d-2 : ℕ) : ℝ) = wheelSpan d := by
    exact Nat.cast_sub (show 2 ≤ 8*d by omega)
  simp only [rimPoint,H,ite_false]
  simp only [wheelY,rimTop]
  rw [h]
  congr 1
  ring

theorem rimPoint_left {d : ℕ} (hd : 0 < d) :
    rimPoint (rimLeft hd) = (-1,0) := by
  have H : (rimLeft hd).val+1 = 8*d := by change 8*d-1+1 = 8*d; omega
  simp [rimPoint,H]

theorem wheelPoint_rim {d : ℕ} (hd : 0 < d) (i : Fin (8*d)) :
    wheelPoint (rimVertex hd i) = rimPoint i := by
  have Hr := (spokeRadius_eq_one hd (⟨d-1,by omega⟩ : Fin d)).mpr (by change d-1+1=d; omega)
  change dil (spokeRadius (⟨d-1,by omega⟩ : Fin d)) (rimPoint i) = _
  rw [Hr]
  simp [dil]

def rimBottomInterior (m : ℝ) (P : Plane) : Prop :=
  0 < triangleRight P ∧ triangleLower m P = 0 ∧ 0 < triangleUpper m P

def rimTopInterior (m : ℝ) (P : Plane) : Prop :=
  0 < triangleRight P ∧ 0 < triangleLower m P ∧ triangleUpper m P = 0

def rimSideInterior {d : ℕ} (i : Fin (8*d)) (P : Plane) : Prop :=
  triangleRight P = 0 ∧ 0 < triangleLower (wheelSpan d) P ∧ 0 < triangleUpper (wheelSpan d) P ∧
  wheelY i < P.2 ∧ P.2 < wheelY i + 2

def rimSideEdge {d : ℕ} (hd : 0 < d) (i : Fin (8*d)) : Sym2 (WheelV d) :=
  s(rimVertex hd i,rimVertex hd ⟨(i.val+1) % (8*d),Nat.mod_lt _ (by omega)⟩)

theorem rimSegmentInterior {d : ℕ} (hd : 0 < d) {i j : Fin (8*d)} (h : rimAdj (8*d) i.val j.val)
    {P : Plane} (hp : OpenSegment (rimPoint i) (rimPoint j) P) :
    (s(rimVertex hd i,rimVertex hd j) = s(rimVertex hd (rimZero hd),rimVertex hd (rimLeft hd)) ∧
      rimBottomInterior (wheelSpan d) P) ∨
    (s(rimVertex hd i,rimVertex hd j) = s(rimVertex hd (rimTop hd),rimVertex hd (rimLeft hd)) ∧
      rimTopInterior (wheelSpan d) P) ∨
    ∃ k, s(rimVertex hd i,rimVertex hd j) = rimSideEdge hd k ∧ rimSideInterior k P := by
  have bottom (hp : OpenSegment (rimPoint (rimZero hd)) (rimPoint (rimLeft hd)) P) :
      rimBottomInterior (wheelSpan d) P := by
    rw [rimPoint_zero,rimPoint_left] at hp
    obtain ⟨t,ht,ht',rfl⟩ := hp
    have H := mul_pos (sub_pos.mpr ht') (wheelSpan_pos hd)
    unfold rimBottomInterior triangleRight triangleLower triangleUpper
    simp only [lerp]
    refine ⟨by linarith, by ring, by linarith [H]⟩
  have top (hp : OpenSegment (rimPoint (rimTop hd)) (rimPoint (rimLeft hd)) P) :
      rimTopInterior (wheelSpan d) P := by
    rw [rimPoint_top,rimPoint_left] at hp
    obtain ⟨t,ht,ht',rfl⟩ := hp
    have H := mul_pos (sub_pos.mpr ht') (wheelSpan_pos hd)
    unfold rimTopInterior triangleRight triangleLower triangleUpper
    simp only [lerp]
    refine ⟨by linarith, by linarith [H], by ring⟩
  have side (i j : Fin (8*d)) (hij : i.val+1 = j.val)
      (hp : OpenSegment (rimPoint i) (rimPoint j) P) :
      (s(rimVertex hd i,rimVertex hd j) = s(rimVertex hd (rimTop hd),rimVertex hd (rimLeft hd)) ∧
        rimTopInterior (wheelSpan d) P) ∨
      ∃ k, s(rimVertex hd i,rimVertex hd j) = rimSideEdge hd k ∧ rimSideInterior k P := by
    have hi := i.isLt
    have hj := j.isLt
    by_cases hJ : j.val+1 = 8*d
    · have hJ' : j = rimLeft hd := Fin.ext (by change j.val = 8*d-1; omega)
      have hI : i = rimTop hd := Fin.ext (by change i.val = 8*d-2; omega)
      subst i; subst j
      exact Or.inl ⟨rfl,top hp⟩
    · have hI : i.val+1 ≠ 8*d := by omega
      have hd' : i.val+1 < 8*d := by omega
      have hJ' : j.val+1 < 8*d := by omega
      have hY : wheelY j = wheelY i + 2 := by
        have h : (i.val:ℝ)+1 = j.val := by exact_mod_cast hij
        unfold wheelY; linarith
      obtain ⟨hiY,_⟩ := wheelY_bounded hd'
      obtain ⟨_,hjY⟩ := wheelY_bounded hJ'
      simp only [rimPoint,hI,hJ,ite_false,hY] at hp
      obtain ⟨t,ht,ht',rfl⟩ := hp
      apply Or.inr
      refine ⟨i,?_,?_⟩
      · have he : j = (⟨(i.val+1) % (8*d),Nat.mod_lt _ (by omega)⟩ : Fin (8*d)) :=
          Fin.ext (by change j.val = (i.val+1)%(8*d); rw [Nat.mod_eq_of_lt hd',hij])
        unfold rimSideEdge
        rw [← he]
      · unfold rimSideInterior triangleRight triangleLower triangleUpper
        simp only [lerp]
        refine ⟨by ring, by linarith, by linarith, by linarith, by linarith⟩
  rcases h with hij | hji | ⟨hi,hj⟩ | ⟨hj,hi⟩
  · exact Or.inr (side i j hij hp)
  · have H := side j i hji (openSegment_swap.mp hp)
    rw [Sym2.eq_swap (a:=rimVertex hd j) (b:=rimVertex hd i)] at H
    exact Or.inr H
  · have hi' : i = rimZero hd := Fin.ext hi
    have hj' : j = rimLeft hd := Fin.ext (by change j.val = 8*d-1; omega)
    subst i; subst j
    exact Or.inl ⟨rfl,bottom hp⟩
  · have hj' : j = rimZero hd := Fin.ext hj
    have hi' : i = rimLeft hd := Fin.ext (by change i.val = 8*d-1; omega)
    subst i; subst j
    exact Or.inl ⟨Sym2.eq_swap,bottom (openSegment_swap.mp hp)⟩

end KiwiLean.Wave5_7
