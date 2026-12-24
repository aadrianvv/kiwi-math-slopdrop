module

public import KiwiLean.P16a.CrossThinValid
public import KiwiLean.P16a.CrossLiftBasic

/-! Uniform thinning for both original label types. If very large primes
are frequent, pair at those primes before extracting an excess. -/

@[expose] public section
namespace KiwiLean.P16a
open Filter Finset Real Cross
open scoped Nat.Prime

theorem cross_thin :
    ∀ᶠ n : ℕ in atTop, ∀ (t X : ℕ) (i : Bool),
      let L := log n
      let D := log t + log L-L/3
      let d := if i then L/3-1.25*D else L/3-D
      let M := Tilted.reserve d
      10^7 ≤ t → X ≤ n → π X ≤ t/10^12 → 10^8 ≤ D → D ≤ 0.18*L →
      L/3+D-100 ≤ log (X+1:ℝ) → 10^10*M ≤ t → log (2+(t:ℝ)/M) ≤ 10*D →
      CrossThin t X M D (admissible i n X) := by
  filter_upwards [thin_valid,cross_prime_count,eventually_ge_atTop 1]
    with n hv hπ hn t X i L D d M ht hx hcount hD hDL hx' hM hlog
  intro ι _ E P he he' hp ha
  have hd : d = if i then L/3-1.25*D else L/3-D := rfl
  have hd₁ : L/3-1.25*D ≤ d := by split at hd <;> linarith only [hd,hD]
  have hd₂ : d ≤ L/3-D := by split at hd <;> linarith only [hd,hD]
  have hD₀ : 0 ≤ D := by linarith only [hD]
  have hMd : 0 ≤ (M:ℝ)*D := by positivity
  have he₀ : t ≤ E.card*1000 := by
    exact_mod_cast (div_le_iff₀ (by norm_num : (0:ℝ)<1000)).mp he
  let big (j : ι) := 3 ≤ (tail d P j).card ∧ ∃ p ∈ tail d P j, L/3+0.8*D < log p
  classical
  let F := E.filter big
  have hf : F ⊆ E := filter_subset _ _
  rcases le_or_gt E.card (4*F.card) with h | h
  · obtain ⟨x,G,hG,hpair,hg,hg',hg''⟩ := pair_large hn hcount hD hDL hx' hd
      (by omega) he' hp ha hf h (fun _ hj => (mem_filter.mp hj).2)
    let L' := if i then 2*(L-(L/3+D)+100) else 2*(L-(L/3+0.8*D))
    have h₁ : L/2 ≤ L' := by unfold L'; split <;> linarith only [hD,hDL]
    have h₂ : L' ≤ 2*L := by unfold L'; split <;> linarith only [hD,hDL]
    obtain ⟨T,hT,hgain,hsize⟩ := hv t X D d L' ht hx hcount rfl hD hDL hd₁ hd₂ h₁ h₂
      hM hlog G (paired d P x) hg hg' (fun e he => (hg'' e he).1)
      (fun e he => paired_valid hd (hg'' e he).2.2)
      (fun e he _ p hv => (hg'' e he).2.1 p (tail_sub _ _ _ hv))
    have hsmall : π ⌊exp (d+10000)⌋₊ ≤ M := hπ d (by linarith only [hd₁,hDL,hD])
      (by linarith only [hd₂,hD])
    refine ⟨labels T,(Bicycle.vertices_mono _ _ hT).trans hG,
      lift_pairs hp hG hpair hT hgain hsmall,?_⟩
    rw [(hpair.subset hT).count,Nat.cast_mul,Nat.cast_ofNat]
    change (T.card:ℝ) ≤ 10^8*M*D at hsize
    linarith only [hsize,hMd]
  let B := E.filter fun j => ¬ big j
  have hb : B ⊆ E := filter_subset _ _
  have hcard : F.card+B.card = E.card := card_filter_add_card_filter_not (s := E) big
  let L' := if i then 2*(L-(L/3+D)+100) else L
  have h₁ : L/2 ≤ L' := by unfold L'; split <;> linarith only [hD,hDL]
  have h₂ : L' ≤ 2*L := by unfold L'; split <;> linarith only [hD,hDL]
  have hbound (j) (hj : j ∈ B) (h3 : 3 ≤ (tail d P j).card) (p) (hp : p ∈ tail d P j) :
      log p ≤ L/3+0.8*D :=
    le_of_not_gt fun h' => (mem_filter.mp hj).2 ⟨h3,p,hp,h'⟩
  obtain ⟨T,hT,hgain,hsize⟩ := hv t X D d L' ht hx hcount rfl hD hDL hd₁ hd₂ h₁ h₂
    hM hlog B P (by omega) ((card_le_card hb).trans he') (fun j hj => hp j (hb hj))
    (fun j hj => admissible_valid (hp j (hb hj)) (ha j (hb hj)) hx' hd) hbound
  change (T.card:ℝ) ≤ 10^8*M*D at hsize
  change (T.biUnion P).card+2*M ≤ T.card at hgain
  exact ⟨T,hT.trans hb,by omega,by linarith only [hsize,hMd]⟩

end KiwiLean.P16a
