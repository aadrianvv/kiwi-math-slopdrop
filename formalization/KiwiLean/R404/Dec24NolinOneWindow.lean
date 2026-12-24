import KiwiLean.R404.Dec24NolinColoredLower
import KiwiLean.R404.Dec24NolinColoredUpper
import KiwiLean.R404.Dec24NolinLengthExpansion
/-! All colored root-cluster one-arm powers to a prescribed physical
radius A, uniformly over homogeneous near-critical bias paths. The only
near-critical arm comparison is Nolin's (6.1) on its actual single
uncolored-marker word near p=1/2, within its own characteristic length. No nondegenerate lower bound at p=0 or p=1 is assumed.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock
open scoped ENNReal Topology
def PublishedOneWord : Prop :=
  ∀ ε:ℝ,0<ε→ε<1/2→ ∃ a B ν:ℝ,0<a ∧ 0<B ∧ 0<ν ∧
   ∀ (p:Bias)(n:ℕ),|(p:ℝ)-1/2|<ν→2≤n→embeddedWindow p (nolinLength ε) n →
     a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker n) ≤ (siteLaw p).real (oneMarker n) ∧
     (siteLaw p).real (oneMarker n) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker n)

theorem one_word_to_colored {p:Bias}{a B k K:ℝ}{n:ℕ}
    (pq:(1/4:ℝ)≤p)(ap:0<a)(Bp:0<B)(kp:0<k)(Kp:0<K)(npos:0<n)
    (crit:∀ m:ℕ,0<m→BoxPowers KiwiLean.R398.Arm.critical k K m)
    (cmp:∀ m:ℕ,2≤m→m≤n+1→
       a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m) ≤ (siteLaw p).real (oneMarker m) ∧
       (siteLaw p).real (oneMarker m) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m)) :
      BoxPowers p ((1/4)*a*k*2^(-armExponent)) (max 1 (B*2*K*((1/2:ℝ)^(-armExponent)))) n := by
  exact ⟨colored_word_lower pq ap kp npos crit cmp, colored_word_upper Bp Kp npos crit cmp⟩

theorem common_colored_powers {ε q g η Λ c d A:ℝ} (P:PublishedStrips ε q g η)
    (amp:PublishedLengthAmplification)(oneWord:PublishedOneWord)(a0:0<A)(lp:0<Λ)(dp:0<d)
    (sharp4:PowerOrder (fun R=>Clock.weight (diskExit R)) c)
    (sharp1:Tendsto (fun r:ℝ=>r^armExponent*KiwiLean.R398.Arm.diskProb r) atTop (𝓝 d)) :
    ∃ k K:ℝ,0<k ∧ 0<K ∧ ∀ p:ℝ→Bias,SmallBias Λ p →
       ∀ᶠ R:ℝ in atTop,∀ n:ℕ,0<n → (n:ℝ)≤A*R → BoxPowers (p R) k K n := by
  obtain ⟨e,ep,eh,width⟩:=physical_window_at_any_fixed_scale P amp (A:=A+1) (by linarith) lp sharp4
  obtain ⟨a,B,ν,ap,Bp,νp,cmp⟩:=oneWord e ep eh
  obtain ⟨k,K,kp,Kp,crit⟩:=critical_box_powers dp sharp1
  refine ⟨(1/4)*a*k*2^(-armExponent),max 1 (B*2*K*((1/2:ℝ)^(-armExponent))),by positivity,
    one_pos.trans_le (le_max_left _ _),?_⟩
  intro p h
  filter_upwards [width p h,smallBias_near h (by norm_num:0<(1/4:ℝ)),smallBias_near h νp,eventually_ge_atTop (1:ℝ)] with R win bias νclose big n hn rn
  have almost: (1/4:ℝ)≤p R:=by linarith only [(abs_lt.mp bias).1]
  apply one_word_to_colored almost ap Bp kp Kp hn crit
  intro m mh mn
  apply cmp _ _ νclose mh
  rcases win with pc|lo
  · exact Or.inl pc
  · right
    have mm:(m:ℝ)≤(n:ℝ)+1:=by exact_mod_cast mn
    nlinarith only [mm,rn,lo,big]
#print axioms one_word_to_colored
#print axioms common_colored_powers
end KiwiLean.R404.Triangular.OrdinaryArms
