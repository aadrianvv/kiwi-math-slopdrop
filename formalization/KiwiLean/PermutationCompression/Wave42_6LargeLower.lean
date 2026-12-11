import KiwiLean.PermutationCompression.Wave42_6Extension

namespace KiwiLean.Wave42_6
variable {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
local notation "E" => EuclideanSpace ℝ α

omit [DecidableEq α] in
theorem centered_finrank (hd : 0 < Fintype.card α) :
    Module.finrank ℝ ((ℝ ∙ (onesVector : E))ᗮ : Submodule ℝ E) = Fintype.card α-1 := by
  let W : Submodule ℝ E := ℝ ∙ (onesVector : E)
  have hh : (onesVector : E) ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp hd
    intro H
    have H' := congrArg (fun x : E => x i) H
    norm_num [onesVector] at H'
  have H := Submodule.finrank_add_finrank_orthogonal W
  have hW1 : Module.finrank ℝ W = 1 := finrank_span_singleton hh
  rw [hW1,finrank_euclideanSpace] at H
  change Module.finrank ℝ Wᗮ = (Fintype.card α)-1
  omega

theorem large_compression_lower (hd : 64≤Fintype.card α) (hp : p ≤ Fintype.card α-1)
    (hlarge : Real.sqrt (Fintype.card α)/4 < (p : ℝ)) :
    ∃ V : Submodule ℝ E, Module.finrank ℝ V=p ∧ V≤(ℝ ∙ (onesVector : E))ᗮ ∧
      (1:ℝ)/128 ≤ permMean (fun σ => ‖compression V σ‖) := by
  let r := Real.sqrt (Fintype.card α : ℝ)
  let q := ⌊r/4⌋₊
  let W : Submodule ℝ E := (ℝ ∙ (onesVector : E))ᗮ
  have hr8 : 8 ≤ r := by
    change 8 ≤ Real.sqrt _
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    exact_mod_cast (show (8:ℕ)^2≤Fintype.card α from hd)
  have hq1 : 0<q := (Nat.le_floor_iff (by linarith : 0≤r/4)).mpr (by norm_num; linarith)
  have hqL : r/8 ≤ q := by linarith [Nat.lt_floor_add_one (r/4)]
  have hqU : (q:ℝ)≤r/4 := Nat.floor_le (by linarith)
  have hqp : q≤p := by exact_mod_cast (hqU.trans hlarge.le)
  obtain ⟨U,hU,hUW,hUL⟩ := sparse_compression_lower hd hq1 hqU
  have hD : Module.finrank ℝ W = Fintype.card α-1 := centered_finrank (by omega)
  obtain ⟨V,hUV,hVW,hVV⟩ := exists_dim_extension (W:=W) U hUW (p-q) (by omega)
  refine ⟨V,by omega,hVW,?_⟩
  have L : (1:ℝ)/128 ≤ (q:ℝ)/(16*r) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  exact L.trans (hUL.trans (compressionMean_mono hUV))

#print axioms large_compression_lower
end KiwiLean.Wave42_6
