import DiscPacketCoefficients
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

noncomputable def complexArithmetic : ArithmeticFunction ℤ →+* ArithmeticFunction ℂ where
  toFun e := ⟨fun n => (e n:ℂ), by simp⟩
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    change ((if n=1 then 1 else 0 : ℤ):ℂ) = (if n=1 then 1 else 0)
    split_ifs <;> simp
  map_add' e f := by
    ext n
    change ((e n+f n:ℤ):ℂ) = (e n:ℂ)+(f n:ℂ)
    simp
  map_mul' e f := by
    ext n
    let e' : ArithmeticFunction ℂ := ⟨fun m => (e m:ℂ),by simp⟩
    let f' : ArithmeticFunction ℂ := ⟨fun m => (f m:ℂ),by simp⟩
    change ((e*f) n:ℂ) = (e'*f') n
    rw [ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
    push_cast
    rfl

@[simp] theorem complexArithmetic_apply (e : ArithmeticFunction ℤ) (n : ℕ) :
    complexArithmetic e n = (e n:ℂ) := rfl

noncomputable def reciprocalIndex : ArithmeticFunction ℂ :=
  ⟨fun n => (n:ℂ)⁻¹, by simp⟩

theorem complexDelta_mul (k : ℕ) (hk : k≠0) (c : ℤ) (f : ArithmeticFunction ℂ) (n : ℕ) :
    (complexArithmetic (divisorDelta k hk c)*f) n =
      if k∣n then (c:ℂ)*f (n/k) else 0 := by
  classical
  by_cases hn : n=0
  · subst n
    simp
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (f:=fun a b => complexArithmetic (divisorDelta k hk c) a * f b)]
  simp only [complexArithmetic_apply]
  change (∑ i∈n.divisors, ((if i=k then c else 0:ℤ):ℂ)*f (n/i)) = _
  simp only [Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,Finset.sum_ite_eq']
  by_cases hd : k∣n
  · rw [ite_eq_left hd,ite_eq_left (Nat.mem_divisors.mpr ⟨hd,hn⟩)]
  · rw [ite_eq_right hd,ite_eq_right (fun h => hd (Nat.mem_divisors.mp h).1)]

theorem complexPacket_mul (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (f : ArithmeticFunction ℂ) (n : ℕ) :
    (complexArithmetic (eulerPacket E hE)*f) n =
      (E.map (fun a => if a.1∣n then (a.2:ℂ)*f (n/a.1) else 0)).sum := by
  classical
  let ev : ArithmeticFunction ℂ →+ ℂ :=
    { toFun := fun g => g n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (complexArithmetic (eulerPacket E hE)*f) = _
  unfold eulerPacket
  rw [map_multiset_sum,← Multiset.sum_map_mul_right,map_multiset_sum]
  simp only [Multiset.map_map,Function.comp_def]
  have H (a : {x // x∈E}) : ev (complexArithmetic (divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)*f) =
      (if a.val.1∣n then (a.val.2:ℂ)*f (n/a.val.1) else 0) :=
    complexDelta_mul _ _ _ _ _
  simp_rw [H]
  let F (a : ℕ×ℤ) := if a.1∣n then (a.2:ℂ)*f (n/a.1) else 0
  change (E.attach.map (F ∘ Subtype.val)).sum = (E.map F).sum
  rw [←Multiset.map_map,Multiset.attach_map_val]

theorem weighted_log_from_euler {ι : Type*} [Fintype ι] (w : ι→ℕ)
    (hw : ∀ i,0<w i) (E : Multiset (ℕ×ℤ)) (hE : ∀ a∈E,0<a.1)
    (e : ArithmeticFunction ℤ)
    (he : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = eulerPacket E hE) :
    ∀ n, (∑ i, if w i∣n then -(complexArithmetic e*reciprocalIndex) (n/w i) else 0) =
      packetLogCoeff E n := by
  classical
  intro n
  let b := complexArithmetic e * reciprocalIndex
  have H : (∑ i, complexArithmetic (divisorDelta (w i) (hw i).ne' 1)) * b =
      complexArithmetic (eulerPacket E hE)*reciprocalIndex := by
    rw [←map_sum,show b=complexArithmetic e*reciprocalIndex from rfl,←mul_assoc,←map_mul,he]
  have Hn := congrArg (fun x : ArithmeticFunction ℂ => x n) H
  rw [Finset.sum_mul] at Hn
  let ev : ArithmeticFunction ℂ →+ ℂ :=
    { toFun := fun g => g n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev _ = _ at Hn
  rw [map_sum] at Hn
  change (∑ i, (complexArithmetic (divisorDelta (w i) (hw i).ne' 1)*b) n) =
    (complexArithmetic (eulerPacket E hE)*reciprocalIndex) n at Hn
  simp_rw [complexDelta_mul,Int.cast_one,one_mul] at Hn
  rw [complexPacket_mul E hE] at Hn
  have hn := congrArg Neg.neg Hn
  rw [←Finset.sum_neg_distrib,←Multiset.sum_map_neg] at hn
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (hn.trans ?_)
  · split_ifs <;> first | rfl | simp only [neg_zero]
  · unfold packetLogCoeff
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    dsimp only [Function.comp_apply,reciprocalIndex]
    split_ifs <;> simp

#print axioms weighted_log_from_euler
end KiwiLean.P3a
