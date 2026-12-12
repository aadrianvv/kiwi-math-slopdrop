module

public import KiwiLean.SpeyerP2bcSupport.P2bReserveDeformation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer KiwiLean.Speyer.Structure KiwiLean.Speyer.Structure.Penultimate Matroid Set Filter
open scoped Classical Topology BigOperators

noncomputable def cohoDenom {n : ℕ} (a : Fin (n+1)→ℝ) : ℝ :=
  ∏ i : Fin n, (a i.castSucc-a i.succ)

noncomputable def cohoChart {n : ℕ} (M : Matroid (Fin (n+2))) (z : Fin (n+2)→ℝ)
    (a b : ℝ) : ℝ :=
  ∑ s : FinOrder (n+2),
    (∏ i∈orderQ M s,(a-z (s i))) * (∏ i∈orderQ M s,(b-z (s i))) / cohoDenom (z ∘ s)

theorem cohoDenom_ne {n : ℕ} (z : Fin (n+1)→ℝ) (hz : Function.Injective z) :
    cohoDenom z≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (fun h=>(Fin.castSucc_lt_succ (i:=i)).ne (hz h)))

theorem chart_radial_deformation {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (w₁ w₂ l u z : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (w₂-w₁))
    (hcap : CapturesShiftedFaces w₁ w₂ l u) (hz : Function.Injective z)
    (k : ℕ) (hk : k+(n+1)=2*(n+2-M.eRank.toNat))
    (htag : ∀ i : RawTropicalProfiles w₁ w₂ l u,
      k≤(Finset.univ\rawChartTag M w₁ w₂ l u i).card)
    (a b : ℝ) :
    let I := RawTropicalProfiles w₁ w₂ l u
    let _ := Fintype.ofFinite I
    cohoChart M z a b =
      ∑ i : I, if (Finset.univ\rawChartTag M w₁ w₂ l u i).card=k then
        (rawChartWeight w₁ w₂ l u i : ℝ) *
          ∏ x∈Finset.univ\rawChartTag M w₁ w₂ l u i, ((if x.1 then a else b)-z x.2)
      else 0 := by
  intro I inst
  let : Fintype I := inst
  let C (i : I) := Finset.univ\rawChartTag M w₁ w₂ l u i
  let Z (x : Bool×Fin (n+2)) := z x.2
  let V (x : Bool×Fin (n+2)) := if x.1 then a else b
  let f (i : I) (t : ℝ) := ∏ x∈C i, (V x-Z x+t*V x*Z x)
  let W (i : I) : ℝ := rawChartWeight w₁ w₂ l u i
  let e (i : I) : ℕ := (C i).card-k
  let tgt (t : ℝ) : ℝ := ∑ s : FinOrder (n+2),
    (∏ i∈orderQ M s, (a-z (s i)+t*a*z (s i))) *
    (∏ i∈orderQ M s, (b-z (s i)+t*b*z (s i))) *
    (∏ i : Fin (n+1), (1+t*z (s i.castSucc))) / cohoDenom (z ∘ s)
  have fcont (i : I) : Continuous (f i) := by
    unfold f
    exact continuous_finsetProd _ (fun j _=>by fun_prop)
  have tcont : Continuous tgt := by
    unfold tgt
    apply continuous_finsetSum
    intro s _
    have A (a' : ℝ) : Continuous (fun t : ℝ=>∏ i∈orderQ M s,(a'-z (s i)+t*a'*z (s i))) :=
      continuous_finsetProd _ (fun i _=> by fun_prop)
    have B : Continuous (fun t : ℝ=>∏ i : Fin (n+1), (1+t*z (s i.castSucc))) :=
      continuous_finsetProd _ (fun i _=> by fun_prop)
    exact (((A a).mul (A b)).mul B).div_const _
  have HE : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), tgt t = ∑ i : I,W i*t^(e i)*f i t := by
    filter_upwards [eventually_deformation_nonzero z] with t ht
    let T (i : Fin (n+2)) : ℝˣ := Units.mk0 (1+t*z i) (ht.2 i)
    have htI : Function.Injective T := by
      intro i j h
      have hh := congrArg (fun x : ℝˣ => (x:ℝ)) h
      change 1+t*z i=1+t*z j at hh
      exact hz (mul_left_cancel₀ ht.1 (add_left_cancel hh))
    have hL : orderedQuotientLocalization M T (-1+t*a) (-1+t*b) = t^k*tgt t := by
      unfold orderedQuotientLocalization tgt
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      simp only [T,Units.val_mk0,local_deformed_product _ hg]
      have D := deformed_ratioPathDenom (z ∘ s) t (fun i=>ht.2 (s i))
      simp only [Function.comp_apply] at D
      rw [D]
      have hden := cohoDenom_ne (z ∘ s) (hz.comp s.injective)
      have hd' : (∏ i : Fin (n+1), (1+t*z (s i.castSucc))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun i _=>ht.2 _)
      change (t^(n+2-M.eRank.toNat) * _)* (t^(n+2-M.eRank.toNat) * _) /
        (t^(n+1)*cohoDenom (z ∘ s)/(∏ i : Fin (n+1),(1+t*z (s i.castSucc)))) =
        t^k * (_ * _ * _ / cohoDenom (z ∘ s))
      rw [div_div_eq_mul_div]
      calc
        _ = (t^(2*(n+2-M.eRank.toNat)) *
          ((∏ i∈orderQ M s,(a-z (s i)+t*a*z (s i))) *
           (∏ i∈orderQ M s,(b-z (s i)+t*b*z (s i))) *
           (∏ i : Fin (n+1),(1+t*z (s i.castSucc))))) /
          (t^(n+1)*cohoDenom (z ∘ s)) := by rw [pow_mul,pow_two]; ring
        _ = _ := by rw [←hk,pow_add]; field_simp [ht.1,hden]; ac_rfl
    have he := exact_raw_quotient_localization M hg w₁ w₂ l u hgen hcap T htI (-1+t*a) (-1+t*b)
    change orderedQuotientLocalization M T (-1+t*a) (-1+t*b) =
      ∑ i : I, W i * ∏ x∈C i,(1+(if x.1 then -1+t*a else -1+t*b)*(T x.2 : ℝ)) at he
    rw [hL] at he
    apply mul_left_cancel₀ (pow_ne_zero _ ht.1)
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have H (x : Bool×Fin (n+2)) : (if x.1 then -1+t*a else -1+t*b) = -1+t*V x := by
      rcases x with ⟨_ | _,j⟩ <;> simp [V]
    simp only [H, T,Units.val_mk0,←show ∀ x,Z x=z x.2 from fun _=>rfl]
    rw [show (∏ x∈C i,(1+(-1+t*V x)*(1+t*Z x))) = t^(C i).card*f i t
      from deformed_missingLabels _ _ _ _]
    have H' : (C i).card=k+e i := by
      have E := htag i
      change k≤(C i).card at E
      dsimp [e]
      omega
    rw [H',pow_add]
    ring
  have E := finite_deformation_limit W f fcont e tgt tcont HE
  have E0 : tgt 0=cohoChart M z a b := by simp [tgt,cohoChart]
  rw [E0] at E
  refine E.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have H := htag i
  change k≤(C i).card at H
  have ee : e i=0 ↔ (C i).card=k := by dsimp [e]; omega
  simp [ee, f, W, V, Z, C]

#print axioms chart_radial_deformation
end KiwiLean.Speyer.Structure.Cells
