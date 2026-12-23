import KiwiLean.S0002.PerturbationPolynomial

/-! Literal common-denominator clearing of the original 18 perturbation
terms, valid in every commutative ring, including Laurent polynomials. -/
namespace KiwiLean.S0002.PerturbationClear
open Perturbation
variable {R : Type*} [CommRing R]

def validTerms (ts : List Term) : Prop := ∀ p ∈ ts, p.1 ≤ 6 ∧ 4*p.1+6*p.2.1 ≤ 24

def numerator (L r t : R) : List Term → R
  | [] => 0
  | (i,j,a)::ts => (a:R)*2^(6-i)*L^(24-4*i-6*j)*r^i*t^j+numerator L r t ts

def dNumerator (L r t dr dt : R) : List Term → R
  | [] => 0
  | (i,j,a)::ts => (a:R)*2^(6-i)*L^(24-4*i-6*j)*
      ((i:R)*r^(i-1)*dr*t^j+r^i*((j:R)*t^(j-1)*dt))+dNumerator L r t dr dt ts

lemma common_factors (L : R) {i j : ℕ} (hi : i≤6) (hd : 4*i+6*j≤24) :
    2^(6-i)*(L^(24-4*i-6*j))*((2:R)^i*L^(4*i))*L^(6*j) = (2:R)^6*L^24 := by
  have h2 : (2:R)^(6-i)*(2:R)^i=(2:R)^6 := by rw [←pow_add, Nat.sub_add_cancel hi]
  have hL : L^(24-4*i-6*j)*L^(4*i)*L^(6*j)=L^24 := by
    rw [←pow_add,←pow_add]
    congr 1
    omega
  calc
    _ = ((2:R)^(6-i)*(2:R)^i)*(L^(24-4*i-6*j)*L^(4*i)*L^(6*j)) := by ring
    _ = _ := by rw [h2,hL]

theorem clear_poly (L r t : R) (ts : List Term) (h : validTerms ts) :
    numerator L (2*L^4*r) (L^6*t) ts = 2^6*L^24*poly r t ts := by
  induction ts with
  | nil => simp [numerator,poly]
  | cons p ts ih =>
    obtain ⟨i,j,a⟩ := p
    have H := h (i,j,a) (by simp)
    have ht : validTerms ts := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have hF := common_factors L H.1 H.2
    simp only [numerator,poly,ih ht,mul_add,mul_pow,←pow_mul]
    calc
      _ = ((2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^i*L^(4*i))*L^(6*j))*((a:R)*r^i*t^j) +
          2^6*L^24*poly r t ts := by ring
      _ = _ := by rw [hF]; ring

lemma derivative_common_r (L : R) {i j : ℕ} (hi : 0 < i) (h6 : i≤6) (hd : 4*i+6*j≤24) :
    (2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^(i-1)*L^(4*(i-1)))*(2*L^4)*L^(6*j) = 2^6*L^24 := by
  have he : i-1+1=i := Nat.sub_add_cancel hi
  have h2 : (2:R)^(i-1)*2=2^i := by rw [←pow_succ,he]
  have hL : L^(4*(i-1))*L^4=L^(4*i) := by rw [←pow_add]; congr 1; omega
  calc
    _ = (2:R)^(6-i)*L^(24-4*i-6*j)*(((2:R)^(i-1)*2)*(L^(4*(i-1))*L^4))*L^(6*j) := by ring
    _ = _ := by rw [h2,hL]; exact common_factors L h6 hd

lemma derivative_common_t (L : R) {i j : ℕ} (hj : 0 < j) (h6 : i≤6) (hd : 4*i+6*j≤24) :
    (2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^i*L^(4*i))*L^(6*(j-1))*L^6 = 2^6*L^24 := by
  have hL : L^(6*(j-1))*L^6=L^(6*j) := by rw [←pow_add]; congr 1; omega
  rw [mul_assoc ((2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^i*L^(4*i))), hL]
  exact common_factors L h6 hd

/-- The same clearing for the *actual* directional derivative polynomial. -/
theorem clear_dpoly (L r t dr dt : R) (ts : List Term) (h : validTerms ts) :
    dNumerator L (2*L^4*r) (L^6*t) (2*L^4*dr) (L^6*dt) ts =
      2^6*L^24*dpoly r t dr dt ts := by
  induction ts with
  | nil => simp [dNumerator,dpoly]
  | cons p ts ih =>
    obtain ⟨i,j,a⟩ := p
    have H := h (i,j,a) (by simp)
    have ht : validTerms ts := fun p hp => h p (List.mem_cons_of_mem _ hp)
    have Hr : (a:R)*2^(6-i)*L^(24-4*i-6*j)*
        ((i:R)*(2*L^4*r)^(i-1)*(2*L^4*dr)*(L^6*t)^j) =
        2^6*L^24*((a:R)*((i:R)*r^(i-1)*dr*t^j)) := by
      by_cases hi : i=0
      · simp [hi]
      · have hf := derivative_common_r L (Nat.pos_of_ne_zero hi) H.1 H.2
        simp only [mul_pow,←pow_mul]
        calc
          _ = ((2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^(i-1)*L^(4*(i-1)))*(2*L^4)*L^(6*j))*
                ((a:R)*(i:R)*r^(i-1)*dr*t^j) := by ring
          _ = _ := by rw [hf]; ring
    have Ht : (a:R)*2^(6-i)*L^(24-4*i-6*j)*
        ((2*L^4*r)^i*((j:R)*(L^6*t)^(j-1)*(L^6*dt))) =
        2^6*L^24*((a:R)*(r^i*((j:R)*t^(j-1)*dt))) := by
      by_cases hj : j=0
      · simp [hj]
      · have hf := derivative_common_t L (Nat.pos_of_ne_zero hj) H.1 H.2
        simp only [mul_pow,←pow_mul]
        calc
          _ = ((2:R)^(6-i)*L^(24-4*i-6*j)*((2:R)^i*L^(4*i))*L^(6*(j-1))*L^6)*
                ((a:R)*r^i*(j:R)*t^(j-1)*dt) := by ring
          _ = _ := by rw [hf]; ring
    simp only [dNumerator,dpoly,ih ht,mul_add]
    rw [Hr,Ht]


/-- Integer Laurent numerator definitions, matching the exact verifier. -/
def rawR (L : R) (X : V R) : R := 3*(X 0^4+X 1^4+X 2^4)-L^4
def rawT (X : V R) : R := 27*(X 0^2*X 1^2*X 2^2)
def rawDR (X N : V R) : R := 12*(X 0^3*N 0+X 1^3*N 1+X 2^3*N 2)
def rawDT (X N : V R) : R := 54*(X 0*N 0*X 1^2*X 2^2+X 0^2*X 1*N 1*X 2^2+X 0^2*X 1^2*X 2*N 2)

lemma rawR_scaled (L h : R) (hh : 2*h=1) (x : V R) :
    rawR L (fun i => L*x i)=2*L^4*rIn h x := by
  unfold rawR rIn
  calc
    _ = L^4*(3*(x 0^4+x 1^4+x 2^4)-1) := by ring
    _ = (2*h)*L^4*(3*(x 0^4+x 1^4+x 2^4)-1) := by rw [hh,one_mul]
    _ = _ := by ring

lemma rawT_scaled (L : R) (x : V R) :
    rawT (fun i => L*x i) = L^6*tIn x := by unfold rawT tIn; ring

lemma rawDR_scaled (L h : R) (hh : 2*h=1) (x n : V R) :
    rawDR (fun i => L*x i) (fun i => L*n i)=2*L^4*drIn h x n := by
  unfold rawDR drIn
  calc
    _ = L^4*(12*(x 0^3*n 0+x 1^3*n 1+x 2^3*n 2)) := by ring
    _ = (2*h)*L^4*(12*(x 0^3*n 0+x 1^3*n 1+x 2^3*n 2)) := by rw [hh,one_mul]
    _ = _ := by ring

lemma rawDT_scaled (L : R) (x n : V R) :
    rawDT (fun i => L*x i) (fun i => L*n i) = L^6*dtIn x n := by unfold rawDT dtIn; ring

lemma literal_terms_valid : validTerms Perturbation.terms := by
  intro p hp
  simp [Perturbation.terms] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

/-- The actual polynomial leader, after multiplying numerator coordinates
by L and using the cleared integer powers, is exactly the original fIn. -/
theorem clear_actual_f (L h s : R) (hh : 2*h=1) (hs : 1000*s=1) (x : V R) :
    numerator L (rawR L (fun i => L*x i)) (rawT (fun i => L*x i)) Perturbation.terms =
      (1000*2^6*L^24)*fIn h s x := by
  rw [rawR_scaled L h hh,rawT_scaled,clear_poly _ _ _ _ literal_terms_valid]
  unfold fIn
  calc
    _ = (1000*s)*(2^6*L^24)*poly (rIn h x) (tIn x) Perturbation.terms := by rw [hs,one_mul]
    _ = _ := by ring

/-- The same identity for the actual directional derivative. -/
theorem clear_actual_a (L h s : R) (hh : 2*h=1) (hs : 1000*s=1) (x n : V R) :
    dNumerator L (rawR L (fun i => L*x i)) (rawT (fun i => L*x i))
      (rawDR (fun i => L*x i) (fun i => L*n i))
      (rawDT (fun i => L*x i) (fun i => L*n i)) Perturbation.terms =
      (1000*2^6*L^24)*aIn h s x n := by
  rw [rawR_scaled L h hh,rawT_scaled,rawDR_scaled L h hh,rawDT_scaled,clear_dpoly _ _ _ _ _ _ literal_terms_valid]
  unfold aIn
  calc
    _ = (1000*s)*(2^6*L^24)*dpoly (rIn h x) (tIn x) (drIn h x n) (dtIn x n) Perturbation.terms := by rw [hs,one_mul]
    _ = _ := by ring

end KiwiLean.S0002.PerturbationClear
