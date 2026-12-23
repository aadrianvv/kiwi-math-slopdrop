import KiwiLean.S0002.PerturbationLaurent
import Mathlib.Algebra.MonoidAlgebra.Support

/-! Actual coefficient supports: F is even of bandwidth 24, while the actual
directional derivative A is odd of bandwidth 23. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Complex LaurentPolynomial CircleLaurent Perturbation
open scoped Pointwise

def Band (d : ℕ) (p : Λ) : Prop := ∀ n : ℤ,p.coeff n≠0 →
  -(d:ℤ)≤n ∧ n≤d ∧ n%2=(d:ℤ)%2

namespace Band
lemma zero (d : ℕ) : Band d 0 := by intro n hn; simp at hn
lemma weaken {a b : ℕ} {p : Λ} (hp : Band a p) (h : a≤b) (h' : a%2=b%2) : Band b p := by
  intro n hn; obtain ⟨hl,hu,he⟩:=hp n hn; exact ⟨by omega,by omega,by omega⟩
lemma add {d : ℕ} {p q : Λ} (hp : Band d p) (hq : Band d q) : Band d (p+q) := by
  intro n hn; by_cases h : p.coeff n=0
  · apply hq n; intro h'; apply hn; simp [AddMonoidAlgebra.coeff_add,h,h']
  · exact hp n h
lemma mul {d k : ℕ} {p q : Λ} (hp : Band d p) (hq : Band k q) : Band (d+k) (p*q) := by
  intro n hn
  have K := AddMonoidAlgebra.support_coeff_mul_subset p q (Finsupp.mem_support_iff.mpr hn)
  obtain ⟨a,ha,b,hb,e⟩ := Finset.mem_add.mp K
  obtain ⟨al,au,ap⟩ := hp a (Finsupp.mem_support_iff.mp ha)
  obtain ⟨bl,bu,bp⟩ := hq b (Finsupp.mem_support_iff.mp hb)
  exact ⟨by omega,by omega,by omega⟩
lemma monomial (z : ℂ) (k : ℤ) : Band k.natAbs (C z*T k) := by
  intro n hn; rw [← single_eq_C_mul_T] at hn
  have e : k=n := by by_contra he; exact hn (by rw [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_of_ne' he])
  subst n;omega
lemma constant (z : ℂ) : Band 0 (C z) := by simpa using monomial z 0
lemma nat (z : ℕ) : Band 0 (z:Λ) := by simpa using constant (z:ℂ)
lemma int (z : ℤ) : Band 0 (z:Λ) := by simpa using constant (z:ℂ)
lemma constmul {d : ℕ} {p : Λ} (h : Band d p) (a : ℂ) : Band d (C a*p) := by simpa using (constant a).mul h
lemma nsmul {d : ℕ} {p : Λ} (h : Band d p) (a : ℕ) : Band d ((a:Λ)*p) := by simpa using (nat a).mul h
lemma imul {d : ℕ} {p : Λ} (h : Band d p) (a : ℤ) : Band d ((a:Λ)*p) := by simpa using (int a).mul h
lemma neg {d : ℕ} {p : Λ} (hp : Band d p) : Band d (-p) := by simpa using hp.imul (-1)
lemma sub {d : ℕ} {p q : Λ} (hp : Band d p) (hq : Band d q) : Band d (p-q) := by simpa [sub_eq_add_neg] using hp.add hq.neg
lemma pow {d : ℕ} {p : Λ} (hp : Band d p) (m : ℕ) : Band (d*m) (p^m) := by
  induction m with
  | zero => simpa using nat 1
  | succ m ih => simpa [Nat.mul_succ,pow_succ] using ih.mul hp
end Band

private theorem bandX (e g : Vec) (i : Fin 3) : Band 1 (X e g i) :=
  (Band.monomial _ 1).add (Band.monomial _ (-1))

private theorem bandR (e g : Vec) : Band 4 (rIn (C (1/2)) (X e g)) := by
  have b (i : Fin 3) : Band 4 ((X e g i)^4) := (bandX e g i).pow 4
  have one0 : Band 0 (1:Λ) := by simpa only [Nat.cast_one] using Band.nat 1
  have one4 : Band 4 (1:Λ) := one0.weaken (by decide) (by decide)
  unfold rIn
  exact (((((b 0).add (b 1)).add (b 2)).nsmul 3).sub one4).constmul _
private theorem bandT (e g : Vec) : Band 6 (tIn (X e g)) := by
  have b (i : Fin 3) : Band 2 ((X e g i)^2) := (bandX e g i).pow 2
  exact (((b 0).mul (b 1)).mul (b 2)).nsmul 27
private theorem bandDR (e g n : Vec) : Band 3 (drIn (C (1/2)) (X e g) (fun i ↦ C (n i:ℂ))) := by
  have b (i : Fin 3) : Band 3 ((X e g i)^3*C (n i:ℂ)) := ((bandX e g i).pow 3).mul (Band.constant _)
  exact ((((b 0).add (b 1)).add (b 2)).nsmul 12).constmul _
private theorem bandDT (e g n : Vec) : Band 5 (dtIn (X e g) (fun i ↦ C (n i:ℂ))) := by
  have b := bandX e g
  have c (i : Fin 3) := Band.constant (n i:ℂ)
  exact ((((((b 0).mul (c 0)).mul ((b 1).pow 2)).mul ((b 2).pow 2)).add
      (((((b 0).pow 2).mul (b 1)).mul (c 1)).mul ((b 2).pow 2))).add
      (((((b 0).pow 2).mul ((b 1).pow 2)).mul (b 2)).mul (c 2))).nsmul 54

private def fits : List Term → Bool
  | [] => true
  | (i,j,_)::l => decide (4*i+6*j≤24) && fits l
private theorem bandPoly {r t : Λ} (hr : Band 4 r) (ht : Band 6 t) (l : List Term)
    (ok : fits l=true) : Band 24 (poly r t l) := by
  induction l with
  | nil => exact Band.zero _
  | cons a l ih =>
    obtain ⟨i,j,a⟩ := a; simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ((((hr.pow i).mul (ht.pow j)).imul a).weaken ok.1 (by omega)).add (ih ok.2)

private theorem bandDpoly {r t dr dt : Λ} (hr : Band 4 r) (ht : Band 6 t)
    (hdr : Band 3 dr) (hdt : Band 5 dt) (l : List Term) (ok : fits l=true) : Band 23 (dpoly r t dr dt l) := by
  induction l with
  | nil => exact Band.zero _
  | cons z l ih =>
    obtain ⟨i,j,a⟩ := z; simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at ok
    have B₁ : Band 23 ((i:Λ)*r^(i-1)*dr*t^j) := by
      by_cases h : i=0
      · simp [h];exact Band.zero _
      · exact ((((hr.pow (i-1)).nsmul i).mul hdr).mul (ht.pow j)).weaken (by omega) (by omega)
    have B₂ : Band 23 (r^i*((j:Λ)*t^(j-1)*dt)) := by
      by_cases h : j=0
      · simp [h];exact Band.zero _
      · exact ((hr.pow i).mul (((ht.pow (j-1)).nsmul j).mul hdt)).weaken (by omega) (by omega)
    exact ((B₁.add B₂).imul a).add (ih ok.2)

theorem true_F_band (e g : Vec) : Band 24 (Fpoly e g) :=
  (bandPoly (bandR e g) (bandT e g) terms (by decide)).constmul _
theorem true_A_band (e g n : Vec) : Band 23 (Apoly e g n) :=
  (bandDpoly (bandR e g) (bandT e g) (bandDR e g n) (bandDT e g n) terms (by decide)).constmul _

#print axioms true_F_band
#print axioms true_A_band
end
end KiwiLean.S0002.PhysicalFourier
