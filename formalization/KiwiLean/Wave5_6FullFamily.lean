import KiwiLean.Wave5_6Criterion
import KiwiLean.Wave5_6Family
import Mathlib.Data.Nat.Factorization.Basic

namespace KiwiLean.Wave5_6.FullFamily
open KiwiLean.Wave5_6
open KiwiLean.Wave5_6.General
open KiwiLean.Wave5_6.Family
open KiwiLean.Wave5_6.Criterion
open Filter Topology Finset
open scoped ENNReal

theorem endOf_eq_last (m s : ℕ) (u : List ℕ) :
    some (endOf (kLen:=m) (s+m) u) = ((s::u).getLast?).map (·+m) := by
  induction u generalizing s with
  | nil => simp [endOf]
  | cons i u ih =>
    rw [endOf_cons]
    simpa using ih i

theorem marked_windows_embed {m n : ℕ} (hm : 0 < m) (σ : Perm m)
    (s : List ℕ) (h0 : s.head? = some 0) (hN : s.getLast? = some (n-m))
    (hmn : m ≤ n) (hord : s.Pairwise (· < ·)) (hchain : s.IsChain (fun i j => j < i + m)) :
    ∃ F : {w : Perm n // markedWindows σ s w} → PrefixWord (σ:=σ) n,
      Function.Injective F := by
  classical
  let F (w : {w : Perm n // markedWindows σ s w}) : PrefixWord (σ:=σ) n := by
    let a := liftStarts n s
    have sb (i : ℕ) (hi : i ∈ s) : i<n := by have := (w.property i hi).1; omega
    have hs : startsOf a=s := starts_liftStarts n s hord sb
    have ha : a ⊆ occurrences (σ:=σ) w.val := by
      intro i hi
      have hh := (mem_startsOf (a:=a) (i:=i.val)).2 ⟨i,hi,rfl⟩
      rw [hs] at hh
      have H := w.property i hh
      unfold occurrences
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩
    refine ⟨⟨w.val,⟨a,ha⟩⟩,?_⟩
    cases s with
    | nil => simp at h0
    | cons i u =>
      simp only [List.head?_cons,Option.some.injEq] at h0
      subst i
      refine Or.inr ⟨u,hs,?_,?_⟩
      · have E := endOf_eq_last m 0 u
        rw [hN] at E
        have Eq := Option.some.inj E
        simpa [Nat.sub_add_cancel hmn] using Eq
      · have C := List.isChain_map_of_isChain (S:=fun x y : ℕ => y < x+m) (fun j : ℕ => j+m)
          (fun a b h => show b+m < a+m+m by omega) hchain
        simpa only [List.map_cons,zero_add] using C
  exact ⟨F,fun x y e => Subtype.ext (congrArg (fun w : PrefixWord (σ:=σ) n => w.val.1) e)⟩

theorem marked_windows_growth {p h : ℕ} (hh : 3≤h) (hp : h≤p) :
    ∃ σ : Perm (p+h), (∀ i, (σ i).val+1=value p h i) ∧ ∀ l > 0,
      (period p h*l+1).factorial ≤ (period p h)^(period p h*l+1) *
        Fintype.card (PrefixWord (σ:=σ) (period p h*l+1)) := by
  classical
  obtain ⟨σ,hσ,hgrow⟩ := family_marked_cluster_lower hh hp
  refine ⟨σ,hσ,?_⟩
  intro l hl
  obtain ⟨_,head,last,ord,chain⟩ := markList_shape hh hp hl
  have H := hgrow l hl
  have le : p+h ≤ period p h*l+1 := by
    have E := Nat.mul_le_mul_left (period p h) hl
    unfold period at *
    omega
  obtain ⟨F,hF⟩ := marked_windows_embed (by omega) σ (markList p h l)
    head last le ord chain
  dsimp only at H
  rw [Nat.card_eq_fintype_card] at H
  exact H.trans (Nat.mul_le_mul_left _ (Fintype.card_le_of_injective F hF))

theorem overlap_rule_from_family {p h : ℕ} (hh : 3≤h) (hp : h≤p)
    (σ : Perm (p+h)) (hσ : ∀ i, (σ i).val+1=value p h i)
    (d b : ℕ) (_hd : 0<d) (ep : p=d*(2*b+3)) (eh : h=2*d+1) :
    ∀ s, 0<s → s<p+h → overlapPattern σ s → ∃ t, s=d*t ∧ t%2=1 := by
  intro s hs hs' hov
  have compat : compatible p h s := by
    intro i j
    have H := hov i j
    have e (i j : Fin (p+h)) : value p h i < value p h j ↔ σ i < σ j := by
      rw [← hσ i,← hσ j]
      exact Nat.succ_lt_succ_iff
    exact (e ⟨s+i.val,by omega⟩ ⟨s+j.val,by omega⟩).trans
      (H.trans (e ⟨i.val,by omega⟩ ⟨j.val,by omega⟩).symm)
  rcases (shifts hh hp hs hs').mp compat with rfl | rfl
  · exact ⟨2*b+3,ep,by omega⟩
  · refine ⟨2*b+5,?_,by omega⟩
    rw [ep,eh,← Nat.add_assoc,Nat.add_sub_cancel]
    ring

/-- An arithmetic family of pattern lengths. For d=1 this is every even
length at least six. For d a power of two this is the density-one family. -/
theorem patterned_family_not_entire (d b : ℕ) (hd : 0<d) :
    let m := d*(2*b+5)+1
    let P := 2*(d*(2*b+3))+(2*d+1)-1
    ∃ σ : Perm m, ∃ _ : NeZero m,
      (∀ i, (σ i).val+1 = value (d*(2*b+3)) (2*d+1) i.val) ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius ≤ (P:ℝ≥0∞) ∧
      ∀ f : ℂ → ℂ, f =ᶠ[nhds 0] (fun z => ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹) →
        ¬ Differentiable ℂ f := by
  let p := d*(2*b+3)
  let h := 2*d+1
  obtain ⟨hh,hp,hm,_,_⟩ := length_parameters d b hd
  change 3≤h at hh
  change h≤p at hp
  change p+h=d*(2*b+5)+1 at hm
  let _ : NeZero (p+h) := ⟨by omega⟩
  obtain ⟨σ,hσ,growth⟩ := marked_windows_growth hh hp
  have rule := overlap_rule_from_family hh hp σ hσ d b hd rfl rfl
  have perPos : 0 < period p h := by unfold period; omega
  have H := reciprocal_radius_le_period σ d hd rule (period p h) perPos growth
  have T := reciprocal_has_no_entire_extension σ d hd rule (period p h) perPos growth
  change ∃ σ : Perm (d*(2*b+5)+1), ∃ _ : NeZero (d*(2*b+5)+1), _
  rw [← hm]
  exact ⟨σ,inferInstance,hσ,H,T⟩

#print axioms patterned_family_not_entire

def HasCounterexample (m : ℕ) : Prop :=
  ∃ σ : Perm m, ∃ _ : NeZero m,
    ∀ f : ℂ → ℂ, f =ᶠ[nhds 0] (fun z => ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹) →
      ¬ Differentiable ℂ f

theorem hasCounterexample_length_formula (d b : ℕ) (hd : 0<d) :
    HasCounterexample (d*(2*b+5)+1) := by
  obtain ⟨σ,inst,_,_,he⟩ := patterned_family_not_entire d b hd
  exact ⟨σ,inst,he⟩

/-- All even lengths from six admit a negative answer to the source question. -/
theorem every_even_length_not_entire (m : ℕ) (hm : 6≤m) (even : Even m) :
    HasCounterexample m := by
  obtain ⟨k,hk⟩ := even
  have E : m=1*(2*(k-3)+5)+1 := by omega
  rw [E]
  exact hasCounterexample_length_formula 1 (k-3) (by decide)

/-- Every length outside the two displayed sparse classes admits a
counterexample. This is the density-one family in the proof packet. -/
theorem sparse_exceptions_only (m : ℕ) (hm : 2≤m)
    (hex : ∀ s, m≠1+2^s ∧ m≠1+3*2^s) : HasCounterexample m := by
  obtain ⟨s,u,odd,hu⟩ := Nat.exists_eq_two_pow_mul_odd (show m-1≠0 by omega)
  obtain ⟨v,hv⟩ := odd
  have h1 : u≠1 := by
    intro e
    rw [e,mul_one] at hu
    exact (hex s).1 (by omega)
  have h3 : u≠3 := by
    intro e
    rw [e,mul_comm] at hu
    exact (hex s).2 (by omega)
  have hV : 2≤v := by omega
  have E : m=(2^s)*(2*(v-2)+5)+1 := by
    have U : (2*(v-2)+5) = u := by omega
    rw [U]
    omega
  rw [E]
  exact hasCounterexample_length_formula (2^s) (v-2) (by positivity)

theorem six_letter_family_example :
    ∃ σ : Perm 6, (∀ i, (σ i).val+1 = pattern i.val) ∧
      (complexSeries ((avoidanceEGF (σ:=σ))⁻¹)).radius ≤ 8 ∧
      ∀ f : ℂ → ℂ, f =ᶠ[nhds 0] (fun z => ((complexSeries (avoidanceEGF (σ:=σ))).sum z)⁻¹) →
        ¬ Differentiable ℂ f := by
  obtain ⟨σ,_,hσ,hR,hF⟩ := patterned_family_not_entire 1 0 (by decide)
  refine ⟨σ,?_,hR,hF⟩
  intro i
  have E : ∀ i : Fin 6, value 3 3 i.val = pattern i.val := by decide +kernel
  exact (hσ i).trans (E i)

#print axioms six_letter_family_example
#print axioms every_even_length_not_entire
#print axioms sparse_exceptions_only
end KiwiLean.Wave5_6.FullFamily
