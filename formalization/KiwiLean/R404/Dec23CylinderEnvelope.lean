import KiwiLean.R404.Dec23AnimalCentral
import KiwiLean.R404.Dec23CylinderBias

/-! Any finite colour cylinder has an exact labelled-likelihood envelope in the
original infinite triangular product measure. This uses all possible counts of red and
black sites, including the monochromatic extreme atoms. No pivotal estimate occurs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Finset MeasureTheory Real AnimalTilt
open KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

private def reds {ι : Type*} [Fintype ι] (a : ι → Bool) : ℕ :=
  (univ.filter (fun i => a i = true)).card
private def blacks {ι : Type*} [Fintype ι] (a : ι → Bool) : ℕ :=
  (univ.filter (fun i => ¬a i = true)).card

private theorem atomic_tally {ι : Type*} [Fintype ι] (v : ℝ) (a : ι → Bool) :
    colorWeight v a=v^(reds a)*(1-v)^(blacks a) := by
  have B (b : Bool) : boolWeight v b=if b=true then v else 1-v := by cases b <;> rfl
  simp only [colorWeight,B,Finset.prod_ite,Finset.prod_const,reds,blacks]

private theorem ratio_atom {ι : Type*} [Fintype ι] (v : ℝ) (a : ι → Bool) :
    ratio (reds a) (blacks a) v * colorWeight (1/2) a=colorWeight ((1+v)/2) a := by
  rw [atomic_tally,atomic_tally,ratio]
  have e : (1:ℝ)-1/2=1/2 := by norm_num
  have f : (1+v)/2=(1+v)*(1/2) := by ring
  have g : 1-(1+v)/2=(1-v)*(1/2) := by ring
  rw [e,g,f,mul_pow,mul_pow]
  ring

private theorem ratio_flip (n m : ℕ) (u : ℝ) : ratio m n u=ratio n m (-u) := by
  simp only [ratio,sub_neg_eq_add,←sub_eq_add_neg,mul_comm]

/-- Same pointwise two-endpoint envelope, with a prescribed deterministic upper bound N
on the count of each colour. Reflection removes the asymmetric animal boundary premise. -/
private theorem bounded_envelope {m n N : ℕ} (hN : n≤N) (gN : m≤N) {u t W : ℝ}
    (tp : 0≤t) (th : t≤1/2) (ut : |u|≤t/2) (W0 : 0≤W) :
    let E := exp (20*(N:ℝ)*t^2-t*W/2)
    ratio n m u ≤ exp (W*|u|) + E*(ratio n m t+ratio n m (-t)) ∧
    1 ≤ exp (W*|u|+20*(N:ℝ)*u^2)*ratio n m u + E*(ratio n m t+ratio n m (-t)) := by
  intro E
  have run {j k : ℕ} (jk : k≤9*j) (jN : j≤N) {v : ℝ} (vt : |v|≤t/2) :
      ratio j k v ≤ exp (W*|v|) + E*(ratio j k t+ratio j k (-t)) ∧
      1 ≤ exp (W*|v|+20*(N:ℝ)*v^2)*ratio j k v + E*(ratio j k t+ratio j k (-t)) := by
    obtain ⟨L,R⟩ := envelope jk tp th vt W0
    have le : (j:ℝ)≤N := by exact_mod_cast jN
    have je : exp (20*(j:ℝ)*t^2-t*W/2)≤E := by dsimp only [E]; gcongr
    have ev := add_nonneg ((ratio_pos (n:=j) (m:=k) (show |t|≤1/2 by rwa [abs_of_nonneg tp])).le)
      ((ratio_pos (n:=j) (m:=k) (show |-t|≤1/2 by rwa [abs_neg,abs_of_nonneg tp])).le)
    have rr := mul_le_mul_of_nonneg_right je ev
    have vv := (ratio_pos (n:=j) (m:=k) (vt.trans (by linarith))).le
    exact ⟨L.trans (add_le_add (le_refl _) rr),R.trans (add_le_add
      (mul_le_mul_of_nonneg_right (by gcongr) vv) rr)⟩
  by_cases h : m≤9*n
  · exact run h hN ut
  · have R := run (j:=m) (k:=n) (by omega) gN (v:= -u) (by rwa [abs_neg])
    rw [ratio_flip n m (-u),neg_neg,ratio_flip n m t,ratio_flip n m (-t),neg_neg,
      abs_neg,neg_sq,add_comm (ratio n m (-t))] at R
    exact R

private theorem mass_sum {ι : Type*} [Fintype ι] (p : Icc (0:ℝ) 1) (E : Set (ι → Bool)) :
    (finiteColorLaw p).real E=∑ a ∈ univ.filter (·∈E), colorWeight (p:ℝ) a := by
  rw [measureReal_def,finiteColorLaw_eq_atomic,atomicWeightMeasure_apply _ (colorWeight_nonneg p.2.1 p.2.2),
    ENNReal.toReal_ofReal (eventWeight_nonneg (colorWeight_nonneg p.2.1 p.2.2) _)]
  simp only [eventWeight,Finset.sum_filter]

private theorem sum_bound {ι:Type*} [Fintype ι] (s:Finset ι) (f g h k : ι→ℝ) (G J : ℝ)
    (bounds : ∀ i∈s,f i≤G*g i + J*(h i+k i)) (H : (∑ i∈s,h i)≤1) (K : (∑ i∈s,k i)≤1) (J0 : 0≤J) :
    (∑ i∈s,f i)≤G*(∑ i∈s,g i)+2*J := by
  calc _ ≤ ∑ i∈s,(G*g i + J*(h i+k i)) := Finset.sum_le_sum bounds
       _ = G*(∑ i∈s,g i)+J*((∑ i∈s,h i)+(∑ i∈s,k i)) := by
         rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib]
       _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (add_le_add H K) J0]

theorem finite_cylinder_envelope {ι:Type*} [Fintype ι] (A : Set (ι→Bool)) {N:ℕ}
    (room:Fintype.card ι≤N) {u t W:ℝ} (tp:0≤t) (th:t≤1/2) (ut:|u|≤t/2) (W0:0≤W) :
    let wu:|u|≤1:=ut.trans (by linarith)
    let E:=exp (20*(N:ℝ)*t^2-t*W/2)
    (finiteColorLaw (animalProbability u wu)).real A ≤ exp (W*|u|)*(finiteColorLaw critical).real A + 2*E ∧
    (finiteColorLaw critical).real A ≤ exp (W*|u|+20*(N:ℝ)*u^2)*(finiteColorLaw (animalProbability u wu)).real A + 2*E := by
  intro wu E
  let U := univ.filter (fun a : ι→Bool => a∈A)
  let w (v:ℝ) := (colorWeight ((1+v)/2) : (ι→Bool)→ℝ)
  let f := (colorWeight (1/2) : (ι→Bool)→ℝ)
  have cut {v:ℝ} (pv:|v|≤1) : (∑ a∈U,w v a)≤1 := by
    change (∑ a∈U,colorWeight ((animalProbability v pv):ℝ) a)≤1
    rw [←mass_sum]
    exact measureReal_le_one
  have ep : 0≤E := (exp_pos _).le
  have pos : |t|≤1 := by rw [abs_of_nonneg tp]; linarith
  have neg : |-t|≤1 := by rwa [abs_neg]
  have atom (a:ι→Bool) : w u a≤ exp (W*|u|)*f a + E*(w t a+w (-t) a) ∧
      f a≤exp (W*|u|+20*(N:ℝ)*u^2)*w u a + E*(w t a+w (-t) a) := by
    have rn : reds a≤N := (Finset.card_filter_le ..).trans ((Finset.card_univ).le.trans room)
    have bn : blacks a≤N := (Finset.card_filter_le ..).trans ((Finset.card_univ).le.trans room)
    obtain ⟨lo,hi⟩:=bounded_envelope rn bn tp th ut W0
    have nonneg : 0≤f a := colorWeight_nonneg (by norm_num) (by norm_num) a
    have L:=mul_le_mul_of_nonneg_right lo nonneg
    have R:=mul_le_mul_of_nonneg_right hi nonneg
    change _≤_ ∧ _≤_
    change colorWeight _ a ≤ _*colorWeight _ a + _*(colorWeight _ a+colorWeight _ a) ∧
      colorWeight _ a ≤ _*colorWeight _ a + _*(colorWeight _ a+colorWeight _ a)
    simpa only [one_mul,add_mul,mul_assoc,ratio_atom,E,f] using And.intro L R
  rw [mass_sum,mass_sum]
  exact ⟨sum_bound U (w u) f (w t) (w (-t)) _ E (fun a _ => (atom a).1) (cut pos) (cut neg) ep,
    sum_bound U f (w u) (w t) (w (-t)) _ E (fun a _ => (atom a).2) (cut pos) (cut neg) ep⟩

theorem cylinder_envelope {S : Finset Site} {A : Set Config} (read : EventReads S A) {N:ℕ}
    (room : S.card ≤ N) {u t W:ℝ} (tp:0≤t) (th:t≤1/2) (ut:|u|≤t/2) (W0:0≤W) :
    let wu:|u|≤1:=ut.trans (by linarith)
    let E:=exp (20*(N:ℝ)*t^2-t*W/2)
    (siteLaw (animalProbability u wu)).real A ≤ exp (W*|u|)*(siteLaw critical).real A+2*E ∧
    (siteLaw critical).real A ≤ exp (W*|u|+20*(N:ℝ)*u^2)*(siteLaw (animalProbability u wu)).real A+2*E := by
  intro wu E
  rw [siteLaw_real_eq_finiteColorLaw read,siteLaw_real_eq_finiteColorLaw read]
  exact finite_cylinder_envelope _ (by simpa only [Fintype.card_coe] using room) tp th ut W0

#print axioms finite_cylinder_envelope
#print axioms cylinder_envelope
end KiwiLean.R404.Triangular.RecordCross
end
