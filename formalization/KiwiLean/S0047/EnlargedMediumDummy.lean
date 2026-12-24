import KiwiLean.S0047.EnlargedMediumArithmetic
import KiwiLean.S0047.EnlargedShortCutActual

/-! The three scalar breakpoint checks certify every dummy-containing cut
on the very same selected columns of the desired partition. -/
namespace KiwiLean.S0047.ShortTail.Medium
noncomputable section
open OAI.Saxl Finset Greedy
open scoped BigOperators

lemma affine (A B C D x t y:ℕ) (xt:x≤t) (ty:t≤y)
    (left:A+B*x≤C+D*x) (right:A+B*y≤C+D*y) : A+B*t≤C+D*t:=by
  by_cases h:B≤D
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le xt
    nlinarith only [left,Nat.mul_le_mul_right j h]
  · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le ty
    nlinarith only [right,Nat.mul_le_mul_right j (by omega:D≤B)]

lemma pay_mul (a b t:ℕ) (h:t≤b) : a*(b-t)+a*t=a*b:=by rw [←Nat.mul_add,Nat.sub_add_cancel h]

lemma pay_segment (w:ℕ→ℕ) (c D K s x t y:ℕ) (xt:x≤t) (ty:t≤y) (dom:y≤D)
    (line:∀u,x≤u→u≤y→w u+s*u=K) (low:w x≤c*(D-x)) (high:w y≤c*(D-y)) :
    w t≤c*(D-t):=by
  have LX:=line x le_rfl (xt.trans ty);have LY:=line y (xt.trans ty) le_rfl;have LT:=line t xt ty
  have RX:=pay_mul c D x (by omega);have RY:=pay_mul c D y dom;have RT:=pay_mul c D t (by omega)
  have mid:=affine K c (c*D) s x t y xt ty (by omega) (by omega);omega

lemma below_kink (r p t:ℕ) (pt:t≤p-4) :
    upperWaste r p t+(r/4+(2-r%2))*t=upperWaste r p 0:=by
  have A:=pay_mul (r/4) (p-4) t pt;have B:=pay_mul (2-r%2) (p-1) t (by omega)
  simp only [upperWaste,Nat.sub_zero,Nat.add_mul];omega

lemma above_kink (r p t:ℕ) (lo:p-4≤t) (hi:t≤p-1) :
    upperWaste r p t+(2-r%2)*t=(2-r%2)*(p-1)+6*(1-r%2):=by
  have B:=pay_mul (2-r%2) (p-1) t hi
  simp only [upperWaste,Nat.sub_eq_zero_of_le lo,Nat.mul_zero,Nat.zero_add];omega

lemma good_short {m r:ℕ} (H:good m r=true) :
    heightBound r≤colours m+1 ∧ shortFit m r 0=true ∧ shortFit m r (heightBound r-4)=true ∧ shortFit m r (heightBound r-2)=true :=by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at H
  tauto

lemma true_bound {m r t:ℕ} (OK:good m r=true) (ht:t+2≤heightBound r) :
    upperWaste r (heightBound r) t≤(bottom m+1)/2*(colours m-t):=by
  let p:=heightBound r;let D:=colours m;let c:=(bottom m+1)/2
  obtain ⟨dom,A,B,C⟩:=good_short OK
  change p≤D+1 at dom
  change t+2≤p at ht
  change upperWaste r p t≤c*(D-t)
  unfold shortFit at A B C
  rw [decide_eq_true_eq] at A B C
  by_cases small:t≤p-4
  · apply pay_segment (upperWaste r p) c D (upperWaste r p 0) (r/4+(2-r%2)) 0 t (p-4) (by omega) small (by omega) (fun u _ h=>below_kink r p u h) A B
  · exact pay_segment (upperWaste r p) c D ((2-r%2)*(p-1)+6*(1-r%2)) (2-r%2) (p-4) t (p-2) (by omega) (by omega) (by omega) (fun u l h=>above_kink r p u l (by omega)) B C

theorem finite_dummy_actual {m r q:ℕ} (lo:22≤m) (hi:m≤100) (R:r≤radius m) (qmax:q≤heightBound r)
    (xs:List ℕ) (ord:xs.Pairwise (·≥·)) (cap:∀a∈xs,a≤q) (room:r+4≤(xs.map (min 4)).sum)
    (a:Fin (colours m)→ℕ) (amin:∀i,(bottom m+1)/2≤a i) :
    ∃ ys:List ℕ,Fits ys (xs.map (min 4)) ∧ ys.sum=r ∧ (∀i∈ys,i≤4) ∧
      (r%2=1 ∨ ∀j,0<j→ys.count j%2=0) ∧
      ∀T:Finset (Fin (colours m)),waste xs ys T.card ≤ ∑i∈Tᶜ,a i:=by
  let p:=heightBound r
  have ordcap:∀x∈xs,x≤p:=fun x H=>(cap x H).trans qmax
  have bounds:∀i∈xs.map (min 4),i≤4:=by intro i h;obtain ⟨j,_,rfl⟩:=List.mem_map.mp h;exact min_le_left _ _
  have K:=every_parameter lo hi R
  have pay {ys:List ℕ} (e:∀t,waste xs ys t≤upperWaste r p t) (T:Finset (Fin (colours m))) :
      waste xs ys T.card ≤ ∑i∈Tᶜ,a i:=by
    by_cases small:T.card+2≤p
    · have h: (bottom m+1)/2*(colours m-T.card)≤∑i∈Tᶜ,a i:=calc
        _ = ∑ _i∈Tᶜ, (bottom m+1)/2 :=by simp [Nat.mul_comm,Finset.card_compl]
        _ ≤ _ :=sum_le_sum (fun i _=>amin i)
      exact (e _).trans ((true_bound K small).trans h)
    · rw [waste_vanish xs ys p T.card ordcap (by omega)];exact Nat.zero_le _
  by_cases odd:r%2=1
  · obtain ⟨F,E⟩:=loose_load xs r (by omega)
    exact ⟨_,F,E,F.bounded bounds,Or.inl odd,pay (fun t=>by simpa [upperWaste,odd] using loose_waste xs r p t ordcap)⟩
  · have A:=alternate_enough (xs.map (min 4)) 4 (ord.map (min 4) (fun _ _ h=>by omega)) bounds
    obtain ⟨F,E,Z⟩:=pairs_load xs (r/2) ord (by omega)
    have er:2*(r/2)=r:=by omega
    rw [er] at E
    refine ⟨_,F,E,F.bounded bounds,Or.inr Z,pay (fun t=>?_)⟩
    have H:=paired_waste xs (r/2) p t ord ordcap
    rw [er] at H
    have even:r%2=0:=by omega
    simp only [upperWaste,even,Nat.sub_zero,Nat.mul_one];split at H <;>omega

#print axioms finite_dummy_actual
end
end KiwiLean.S0047.ShortTail.Medium
