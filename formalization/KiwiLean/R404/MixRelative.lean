import KiwiLean.R404.MixPay

/-! # A relative error for both landing cuts -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Shore
variable {R T m l r a n : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

def mass (E : Set Config) := (siteLaw half).real E
def charge (s t : ℕ) := mass (frozen 0 s t)
def joint (s t : ℕ) (E : Set Config) := mass (frozen 0 s t ∩ E)

theorem read_band (s t : ℕ) : ReadsColors (GPSLocal.band 0 s t) (frozen 0 s t) :=
  fun {_ _} he => wildcard_local he (fun {_} _ => rfl)

theorem independent {U V : Set Site} (u : U.Finite) (v : V.Finite)
    (dis : Disjoint U V) (e : ReadsColors U E) (f : ReadsColors V F) :
    mass (E ∩ F) = mass E * mass F :=
  Pivotal.measureReal_inter_of_reads half u v dis
    (fun _ _ h => e (fun {_} hx => h _ hx)) (fun _ _ h => f (fun {_} hx => h _ hx))

theorem excise {U W X Y : Set Config} (sub : U ⊆ X)
    (bound : mass (W ∩ X) ≤ ε) :
    max (mass (U ∩ Y) - ε) 0 ≤ mass ((U \ W) ∩ Y) := by
  have incl : U ∩ Y ⊆ ((U \ W) ∩ Y) ∪ (W ∩ X) := by
    rintro x ⟨hu,hy⟩
    by_cases hw : x ∈ W
    · exact .inr ⟨hw,sub hu⟩
    exact .inl ⟨⟨hu,hw⟩,hy⟩
  apply max_le _ measureReal_nonneg
  exact sub_le_iff_le_add.mpr ((measureReal_mono incl).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl bound)))

theorem left_loss (rp : 1 ≤ R) (M : Mesh (2*R) m r n) (loss : mass (unsafeCut (2*R) m r n) ≤ ε) :
    max (joint 0 (4*R) E - ε * charge 0 R) 0 ≤
      mass ((frozen 0 0 (4*R) \ unsafeCut (2*R) m r n) ∩ E) := by
  have sep : Disjoint (Shore.band (2*R)) (GPSLocal.band 0 0 R) := by
    apply disjoint_left.mpr
    intro x h hx
    have d := h.1
    have low : latticeDist 0 x ≤ R := hx.1
    omega
  apply excise (X:=frozen 0 0 R) (fun _ h => wildcard_crop le_rfl rp (by omega) h)
  rw [independent (band_finite _) (finite_band ..) sep
    (fun {_ _} h => unsafe_reads M _ _ (fun _ hx => h hx)) (read_band ..)]
  exact mul_le_mul_of_nonneg_right loss measureReal_nonneg

theorem right_loss (tp : 1 ≤ T) (M : Mesh (16*R) l a n)
    (loss : mass (unsafeCut (16*R) l a n) ≤ ε) :
    max (joint (8*R) T F - ε * charge (32*R) T) 0 ≤
      mass ((frozen 0 (8*R) T \ unsafeCut (16*R) l a n) ∩ F) := by
  have sep : Disjoint (Shore.band (16*R)) (GPSLocal.band 0 (32*R) T) := by
    apply disjoint_left.mpr
    intro x h hx
    have d := h.2
    exact hx.2 (show latticeDist 0 x ≤ 32*R by omega)
  apply excise (X:=frozen 0 (32*R) T) (fun _ h => wildcard_crop (by omega) tp le_rfl h)
  rw [independent (band_finite _) (finite_band ..) sep
    (fun {_ _} h => unsafe_reads M _ _ (fun _ hx => h hx)) (read_band ..)]
  exact mul_le_mul_of_nonneg_right loss measureReal_nonneg

theorem cut_independent (M : Mesh (2*R) m r n) (L : Mesh (16*R) l a n)
    (er : ReadsColors (boxAround 0 R) E) (fin : S.Finite) (fr : ReadsColors S F)
    (out : ∀ x ∈ S, 32*R ≤ latticeDist 0 x) (rp : 1 ≤ R) :
    mass (((frozen 0 0 (4*R) \ unsafeCut (2*R) m r n) ∩ E) ∩
      ((frozen 0 (8*R) T \ unsafeCut (16*R) l a n) ∩ F)) =
    mass ((frozen 0 0 (4*R) \ unsafeCut (2*R) m r n) ∩ E) *
      mass ((frozen 0 (8*R) T \ unsafeCut (16*R) l a n) ∩ F) := by
  let V := GPSLocal.band 0 (8*R) T ∪ (Shore.band (16*R) ∪ S)
  have vf : V.Finite := (finite_band ..).union ((band_finite _).union fin)
  apply independent (finite_boxAround 0 (4*R)) vf
  · apply disjoint_left.mpr
    intro x hx hy
    have low : latticeDist 0 x ≤ 4*R := hx
    rcases hy with y|y|y
    · exact y.2 (show latticeDist 0 x ≤ 8*R by omega)
    · have := y.1;omega
    have := out x y;omega
  · intro w z eq
    exact and_congr (and_congr (read_band _ _ (eq.mono sdiff_subset))
      (not_congr (unsafe_reads M _ _ (fun x hx => eq (show latticeDist 0 x ≤ 4*R by
        have := hx.2;omega))))) (er (eq.mono fun _ hx => Nat.le_trans hx (by omega)))
  intro w z eq
  exact and_congr (and_congr (read_band _ _ (eq.mono subset_union_left))
    (not_congr (unsafe_reads L _ _ (fun _ hx => eq (Or.inr (Or.inl hx))))))
    (fr (eq.mono (subset_union_right.trans subset_union_right)))

#print axioms cut_independent
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
