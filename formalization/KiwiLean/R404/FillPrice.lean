import KiwiLean.R404.FillGap

/-! # The uniform error when the interior disks are made free -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
open Set Filter MeasureTheory Clock GPSLocal GPSLocal.Splice GPSMarks Bridge
open scoped Classical
variable {k : ℕ} {e γ ρ : ℝ} {y : Tuple k}
open Snapshot
open scoped Topology

def exterior (e γ ρ δ : ℝ) (S : Finset Index) (B : Finset Site) (y : Tuple k)
    (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (exits (ρ*R) A) (observe A ⌊δ*R⌋₊ (microRadius e R) S B γ p n)

theorem conditional_le_exterior (e γ ρ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :
    conditional e γ ρ S B y p n ≤ exterior e γ ρ δ S B y p n :=
  div_le_div_of_nonneg_right
    (measureReal_mono (fun w h => ⟨h.2,w,h.1,fun {_} _ => rfl⟩)) measureReal_nonneg

theorem error {A : Finset Site} {R : ℝ} (rp : 0 ≤ R) {L : ℕ}
    (size : 2*(R+2) ≤ L) (sep : Spaced A (2*L+1))
    {r b s t : ℕ} (r1 : 1 ≤ r) (rb : r+1 < b) (bs : b+1 < s) (st : s < t)
    (near : 2*(s:ℝ) < R) (sl : s < L) {δ : ℝ} (dp : 0 ≤ δ)
    (left : (siteLaw half).real (unsafeBand r b) ≤ δ * Clock.weight (Clock.diskExit R))
    (right : (siteLaw half).real (unsafeBand b s) ≤ δ * Clock.weight (Clock.diskExit R))
    (gap : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → latticeDist i j + s < t ∨ t+s < latticeDist i j)
    {E F : Set Config} (pass : ∀ {w}, Clean A r b s t w → w ∈ E → w ∈ F) :
    Bridge.probe (exits R A) E ≤
      (siteLaw half).real (F ∩ exits R A) / (siteLaw half).real (exits R A) +
        2 * A.card * δ := by
  let μ := siteLaw half
  let G := exits R A
  have a := band_conditional rp size sep (by omega) (by omega) left
  have c := band_conditional rp size sep (by omega) sl.le right
  have cover : G ∩ E ⊆ (F ∩ G) ∪ ((bands r b A ∩ G) ∪ (bands b s A ∩ G)) := by
    rintro w ⟨h,m⟩
    by_cases first : w ∈ bands r b A
    · exact .inr (.inl ⟨first,h⟩)
    by_cases last : w ∈ bands b s A
    · exact .inr (.inr ⟨last,h⟩)
    have apart : Spaced A (2*s+2) :=
      fun i hi j hj ne => le_trans (by omega : 2*s+2 ≤ 2*L+1) (sep i hi j hj ne)
    exact .inl ⟨pass (clean_of_good r1 rb bs st near apart gap h first last) m,h⟩
  have bd := (measureReal_mono (μ:=μ) cover).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl
      ((measureReal_union_le ..).trans (add_le_add a c))))
  apply (div_le_div_of_nonneg_right bd measureReal_nonneg).trans
  rw [add_div,add_div]
  have aux : A.card * δ * μ.real G / μ.real G ≤ A.card * δ := by
    rcases (show 0 ≤ μ.real G from measureReal_nonneg).eq_or_lt with h|h
    · rw [← h,div_zero]
      exact mul_nonneg (Nat.cast_nonneg _) dp
    rw [mul_div_cancel_right₀ _ h.ne']
  change _ + (↑A.card * δ * μ.real G / μ.real G + ↑A.card * δ * μ.real G / μ.real G) ≤ _
  linarith only [aux]

abbrev Experiment := Finset Site → ℕ → ℕ → Finset Site → ℕ → Set Config

def cost (e γ ρ δ : ℝ) (y : Tuple k) (E : Experiment) (B : Finset Site) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (exits (ρ*R) A) (E A ⌊δ*R⌋₊ (microRadius e R) B n)

theorem transfer_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y)
    {u : ℝ} (up : 0 < u) (E F : Experiment)
    (move : ∀ {A B : Finset Site} {r b s t n : ℕ} {w : Config}, A.card ≤ k → Clean A r b s t w →
      (4/3 + 2*((s+r:ℕ):ℝ))/meshRadius n < u/2 →
      (∀ i ∈ A, ∀ z ∈ boxAround i s, cell ⌊γ*meshRadius n⌋₊ z = cell ⌊γ*meshRadius n⌋₊ i) →
      w ∈ E A r t B n → w ∈ F A r t B n)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ B,
      cost e γ ρ δ y E B n ≤ cost e γ ρ δ y F B n + ε := by
  let c := ε/(2*(k+1:ℝ))
  have cp : 0 < c := by unfold c;positivity
  have tiny : 0 < min (ρ/4) (u/16) := by positivity
  obtain ⟨a,ga,cell,ap,near⟩ := ((gap_limit gp (by linarith) free).and
    ((single_cell gp inside).and (Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds tiny).filter_mono nhdsWithin_le_nhds)))).exists
  have ap : 0 < a := ap
  obtain ⟨b,bs,bp⟩ := ((bands_rare dp order pos ap cp).and self_mem_nhdsWithin).exists
  filter_upwards [bands_rare dp order pos (show 0 < b from bp) cp] with δ rb
  filter_upwards [separated_disks gp pos dist,mesh_big.eventually bs,mesh_big.eventually rb,ga,
    mesh_big.eventually (eventually_ge_atTop (5/ρ)),
    mesh_big.eventually (eventually_ge_atTop (8/u))] with i sep right left gap lo hi
  intro B
  let R := meshRadius i
  let A := Finset.univ.image (points γ i y)
  let L := ⌊3*ρ*R⌋₊
  let s := ⌊a*R⌋₊
  let r := ⌊δ*R⌋₊
  have rp : 0 < R := mesh_pos i
  have large : 5 ≤ ρ*R := by rw [mul_comm];exact (div_le_iff₀ pos).mp lo
  have sides : 2*(ρ*R+2) ≤ (L:ℝ) := by
    have big : 3*ρ*R < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [large,big]
  have low : (s:ℝ) ≤ a*R := Nat.floor_le (by positivity)
  have size := low.trans (mul_le_mul_of_nonneg_right (lt_min_iff.mp near).1.le rp.le)
  have deep : s < microRadius e R := by
    have top : (↑⌊e*R⌋₊:ℝ) ≤ (microRadius e R:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    apply Nat.cast_lt (α:=ℝ) |>.mp
    linarith only [top,Nat.lt_floor_add_one (e*R),mul_le_mul_of_nonneg_right small rp.le,large,size]
  have inner : 2*(s:ℝ) < ρ*R := by linarith only [large,size]
  have sl : s < L := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [large,sides,size])
  have card : A.card ≤ k := Finset.card_image_le.trans (by simp)
  have fine : (4/3 + 2*((s+r:ℕ):ℝ))/R < u/2 := by
    have big : 8 ≤ u*R := by rw [mul_comm];exact (div_le_iff₀ up).mp hi
    have rs : (r:ℝ) ≤ s := Nat.cast_le.mpr
      (((Nat.lt_of_succ_lt left.2.1).le).trans ((Nat.lt_of_succ_lt right.2.1).le))
    rw [div_lt_iff₀ rp,Nat.cast_add]
    linarith only [big,low,rs,mul_lt_mul_of_pos_right (lt_min_iff.mp near).2 rp]
  have pay := error (mul_pos pos rp).le sides sep left.1 left.2.1 right.2.1 deep inner sl cp.le
    left.2.2 right.2.2 gap (E:=E A r (microRadius e R) B i) (F:=F A r (microRadius e R) B i)
    (fun {_} h => move card h fine (cell i))
  rw [inter_comm (F _ _ _ _ _)] at pay
  apply pay.trans
  apply add_le_add le_rfl
  change 2 * (A.card:ℝ) * c ≤ ε
  calc
    _ ≤ 2 * (k+1:ℝ) * c := by gcongr; exact (Nat.cast_le.mpr card).trans (by simp)
    _ = ε := mul_div_cancel₀ _ (by positivity)

theorem exterior_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y) (S : Finset Index)
    {p q : ℝ} (pp : 0 < p) (pq : p < q) (q1 : q < 1)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ B,
      exterior e γ ρ δ S B y p n ≤ conditional e γ ρ S B y q n + ε := by
  obtain ⟨u,up,move⟩ := restore S k pp pq q1
  have pay := transfer_approx dp order gp pos small dist inside free up
    (fun A r t B n => observe A r t S B γ p n)
    (fun A _ t B n => guard S B γ q n ∩ hit A t)
    (fun {_ _ _ _ _ _ _ _} card C fine cell h =>
      let ⟨_,hv,eq⟩ := h
      move card (Finset.Subset.refl _) C fine cell eq hv) ep
  apply pay.mono
  intro δ h
  filter_upwards [h] with n ok
  intro B
  have go := ok B
  unfold cost Bridge.probe at go
  simp only [inter_comm (exits _ _) (guard _ _ _ _ _ ∩ _)] at go
  exact go

#print axioms exterior_approx
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Fill
