import KiwiLean.Wave3_7Packages
import Mathlib.Algebra.BigOperators.Fin

/-! The uniform residue sum in the positive-dilation package, expressed on the
grid of order p / gcd(k,p). -/
namespace KiwiLean.Wave3_7
open Finset Polynomial
noncomputable section

private theorem residue_sum (p : ℕ) [NeZero p] (f : ℕ → ℚ) :
    ∑ r : ZMod p, f r.val = ∑ r ∈ range p, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  cases p with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ p => rfl

private theorem block_sum (q g : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ range (g*q), f (r%q) = (g:ℚ)*∑ r ∈ range q, f r := by
  induction g with
  | zero => simp
  | succ g ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    congr 1
    apply sum_congr rfl
    intro x hx
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt (mem_range.mp hx)]

/-- Multiplication by k visits each multiple of g exactly g times, where
g = gcd(k,p). The theorem also covers k=0. -/
theorem sum_mul_residues (p : ℕ) [NeZero p] (k : ℕ) (f : ℕ → ℚ) :
    ∑ r : ZMod p, f ((r*k).val) =
      let g := k.gcd p
      (g:ℚ)*∑ j ∈ range (p/g), f (g*j) := by
  let g := k.gcd p
  let q := p/g
  let h := k/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos p)
  have pq : g*q=p := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have kh : g*h=k := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have qp : 0<q := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.mul_zero] at pq
    exact NeZero.ne p pq.symm
  let : NeZero q := ⟨qp.ne'⟩
  have hc : h.Coprime q := Nat.coprime_div_gcd_div_gcd gp
  let u := ZMod.unitOfCoprime h hc
  have perm : ∑ r : ZMod q, f (g * (r*(h:ZMod q)).val) = ∑ r : ZMod q, f (g*r.val) := by
    exact Equiv.sum_comp (u.mulRight) (fun r : ZMod q => f (g*r.val))
  have replace (r : ℕ) : (r*k)%p = g*((r*h)%q) := by
    rw [← kh,← pq,show r*(g*h)=g*(r*h) by ring,Nat.mul_mod_mul_left]
  calc
    _ = ∑ r : ZMod p, f ((r.val*k)%p) := by
      apply sum_congr rfl; intro r _; rw [ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod]
    _ = ∑ r ∈ range (g*q), f (g*((r*h)%q)) := by
      rw [residue_sum p (fun r => f ((r*k)%p)),pq]; simp_rw [replace]
    _ = (g:ℚ)*∑ j ∈ range q, f (g*((j*h)%q)) := by
      simpa only [Nat.mod_mul_mod] using block_sum q g (fun j => f (g*((j*h)%q)))
    _ = (g:ℚ)*∑ j ∈ range q, f (g*j) := by
      congr 1
      simp only [ZMod.val_mul,ZMod.val_natCast,Nat.mul_mod_mod] at perm
      exact (residue_sum q (fun r => f (g*((r*h)%q)))).symm.trans
        (perm.trans (residue_sum q (fun r => f (g*r))))

/-- The normalized grid formula for the very same sum appearing in
`balanced_wedge_count`. This form can be applied to either cap's Bernoulli residue. -/
theorem average_mul_residues (p : ℕ) [NeZero p] (k : ℕ) (f : ℚ → ℚ) :
    (∑ r : ZMod p, f ((((r*k).val:ℕ):ℚ)/p))/(p:ℚ) =
      let q := p/(k.gcd p)
      (∑ j ∈ range q, f ((j:ℚ)/q))/(q:ℚ) := by
  let g := k.gcd p
  let q := p/g
  have gp : 0<g := Nat.gcd_pos_of_pos_right _ (NeZero.pos p)
  have pq : g*q=p := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have pp : (p:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have gg : (g:ℚ) ≠ 0 := by exact_mod_cast gp.ne'
  have eqp : (g:ℚ)*q=p := by exact_mod_cast pq
  have qq : (q:ℚ) ≠ 0 := by intro hz; rw [hz,mul_zero] at eqp; exact pp eqp.symm
  rw [sum_mul_residues p k (fun j => f ((j:ℚ)/p))]
  change ((g:ℚ)*∑ j ∈ range q, f ((↑(g*j):ℚ)/p))/p = _
  have arg (j : ℕ) : (↑(g*j):ℚ)/p = (j:ℚ)/q := by rw [Nat.cast_mul,← eqp]; field_simp
  simp_rw [arg]
  change ((g:ℚ)*_)/p = _ / (q:ℚ)
  rw [← eqp]; field_simp; rfl

/-- The actual wedge counts in this package admit gcd-invariant coefficients.
At the top degree i the value at phase p/q is exactly one positive constant
times the equally spaced q-point mean of the prescribed cap residue. -/
theorem package_grid_coefficients (p n a U i : ℕ) [NeZero p] (ha : 0<a) (hU : 0<U)
    (Q : ℚ[X]) (f : ℚ → ℚ)
    (hq : ∀ k, (Nat.card (Cap n a p U k) : ℚ) = Q.eval (k:ℚ)+f ((k%p:ℕ)/(p:ℚ))) :
    ∃ (M : List ℕ) (S : ℚ[X]) (H : ℕ → ℕ → ℚ) (C : ℚ),
      (∀ m ∈ M, 0<m) ∧ 0<C ∧
      (∀ k, (M.map fun m => (Nat.card (Wedge n a p U (m*k) (fun _ : Fin i => 1)
          (fun _ => 1)) : ℚ)).sum =
        S.eval (k:ℚ) + ∑ j ∈ range (i+1), (k:ℚ)^j*H j (k.gcd p)) ∧
      ∀ q ∈ p.divisors, H i (p/q) = C*((∑ j ∈ range q, f ((j:ℚ)/q))/(q:ℚ)) := by
  let c : Fin i → ℕ := fun _ => 1
  obtain ⟨M,A,S,E,hM,hA,_,_,htop,_,hcount⟩ :=
    balanced_wedge_given_cap p n a U i ha hU c c Q _ (fun k => by simp) hq
  let H (j g : ℕ) := A j*(g:ℚ)*∑ r ∈ range (p/g), (E (g*r)).coeff j
  let T := (M.map fun (m:ℕ) => S.comp (Polynomial.C (m:ℚ)*X)).sum
  refine ⟨M,T,H,A i*p,hM,mul_pos (hA i) (by exact_mod_cast NeZero.pos p),?_,?_⟩
  · intro k
    rw [hcount k]
    have heval (L : List ℕ) :
        ((L.map fun (m:ℕ) => S.comp (Polynomial.C (m:ℚ)*X)).sum).eval (k:ℚ) =
        (L.map fun (m:ℕ) => S.eval ((m:ℚ)*k)).sum := by
      induction L with
      | nil => simp
      | cons m L ih => simp only [List.map_cons,List.sum_cons,eval_add,eval_comp,eval_mul,eval_C,eval_X,ih]
    dsimp only [T]
    rw [heval]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [sum_mul_residues p k (fun x => (E x).coeff j)]
    dsimp only [H]; ring
  · intro q hqdiv
    obtain ⟨hdiv, _⟩ := Nat.mem_divisors.mp hqdiv
    have qpos := Nat.pos_of_mem_divisors hqdiv
    let g := p/q
    have pq : g*q=p := Nat.div_mul_cancel hdiv
    have gp : 0<g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos p) hdiv) qpos
    have hpg : p/g=q := by nth_rw 1 [← pq]; exact Nat.mul_div_cancel_left _ gp
    have qq : (q:ℚ)≠0 := by exact_mod_cast qpos.ne'
    have gg : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
    have eqp : (g:ℚ)*q=p := by exact_mod_cast pq
    change A i*(g:ℚ)*_ = _
    change A i*(g:ℚ)*(∑ r ∈ range (p/g), (E (g*r)).coeff i) = _
    rw [hpg]
    have he : ∑ r ∈ range q, (E (g*r)).coeff i = ∑ r ∈ range q, f ((r:ℚ)/q) := by
      apply sum_congr rfl
      intro r hr
      have hb : g*r<p := by rw [← pq]; exact Nat.mul_lt_mul_of_pos_left (mem_range.mp hr) gp
      rw [htop,Nat.mod_eq_of_lt hb]
      simp only [c,Nat.cast_one,prod_const_one,one_mul,Nat.cast_mul]
      congr 1
      rw [← eqp]; field_simp
    rw [he,← eqp]; field_simp

#print axioms package_grid_coefficients
#print axioms sum_mul_residues
#print axioms average_mul_residues
end
end KiwiLean.Wave3_7
