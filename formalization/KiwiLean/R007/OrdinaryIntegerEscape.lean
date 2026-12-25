import KiwiLean.R007.OrdinaryIntegerContinuous

/-! Exact set inclusion used by the dyadic large-height escape bill.
The extra final integer is not a new sign test: its gap equals the
last physical gap. A failure anywhere in the entire continuum window
forces either an original integer coupling error or a local cell
interpolation defect on this same sample. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real Set
open scoped Topology

theorem physical_cell_cover {m:ℕ}(mp:0<m){y:ℝ}(hy:y∈Icc 1 ((m:ℝ)+1)):
    ∃ k:ℕ,1≤k ∧ k≤m ∧ (k:ℝ)≤y ∧ y≤(k:ℝ)+1:=by
  have y0:0≤y:=zero_le_one.trans hy.1
  let k:=⌊y⌋₊
  have k1:1≤k:=Nat.le_floor (by simpa only [Nat.cast_one] using hy.1)
  have kl:(k:ℝ)≤y:=Nat.floor_le y0
  have kh:y<(k:ℝ)+1:=Nat.lt_floor_add_one _
  by_cases hm:k≤m
  · exact ⟨k,k1,hm,kl,kh.le⟩
  · have H:m≤k:=le_of_not_ge hm
    exact ⟨m,mp,le_rfl, (by exact_mod_cast H : (m:ℝ)≤k).trans kl,hy.2⟩

def integerCouplingBad {Ω:Type*}(m:ℕ)(η w:ℝ)(G:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ):Set Ω :=
  {z|∃ k:ℕ,1≤k ∧ k≤m+1 ∧ sqrt (k:ℝ)*w*
      exp (-η*endDepth (log ((m:ℝ)+1)) (log (k:ℝ))) <
      |sqrt (k:ℝ)*U (k:ℝ) z-G k z|}

def interpolationBad {Ω:Type*}(m:ℕ)(η w:ℝ)(U:ℝ→Ω→ℝ):Set Ω :=
  {z|∃ k:ℕ,1≤k ∧ k≤m ∧ ∃ y∈Icc (k:ℝ) ((k:ℝ)+1),
     sqrt y*w*exp (-η*endDepth (log ((m:ℝ)+1)) (log y)) <
      |sqrt y*U y z-(((k:ℝ)+1-y)*sqrt (k:ℝ)*U (k:ℝ) z+
       (y-k)*sqrt ((k:ℝ)+1)*U ((k:ℝ)+1) z)|}

def originalIntegerSigns {Ω:Type*}(m:ℕ)(G:ℕ→Ω→ℝ):Set Ω :=
  {z|∀k:ℕ,1≤k→k≤m→G k z≤0}

def continuousSoftWall {Ω:Type*}(m:ℕ)(η D:ℝ)(U:ℝ→Ω→ℝ):Set Ω :=
  {z|∀y∈Icc 1 ((m:ℝ)+1),U y z≤D*exp (-η*endDepth (log ((m:ℝ)+1)) (log y))}

theorem signs_escape_subset_local_errors {Ω:Type*}(m:ℕ)(mp:0<m)
    (η w:ℝ)(en:0≤η)(wp:0≤w)(G:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ)
    (terminal:∀z,G (m+1) z=G m z):
    originalIntegerSigns m G \ continuousSoftWall m η ((2*exp (η*log 2)+1)*w) U ⊆
      integerCouplingBad m η w G U ∪ interpolationBad m η w U:=by
  intro z hz
  classical
  by_contra hb
  have e0:z∉integerCouplingBad m η w G U:=fun h=>hb (Or.inl h)
  have e1:z∉interpolationBad m η w U:=fun h=>hb (Or.inr h)
  apply hz.2
  intro y hy
  obtain ⟨k,kp,km,lo,hi⟩:=physical_cell_cover mp hy
  have simple:∀l:ℕ,1≤l→l≤m+1→G l z≤0:=by
    intro l lp lm
    by_cases h:l≤m
    · exact hz.1 l lp h
    · have eq:l=m+1:=by omega
      rw [eq,terminal];exact hz.1 m mp le_rfl
  have e (l:ℕ)(lp:1≤l)(lm:l≤m+1):
      |sqrt (l:ℝ)*U (l:ℝ) z-G l z|≤sqrt (l:ℝ)*w*
        exp (-η*endDepth (log ((m:ℝ)+1)) (log (l:ℝ))):=
    le_of_not_gt fun h=>e0 ⟨l,lp,lm,h⟩
  have seam:|sqrt y*U y z-(((k:ℝ)+1-y)*sqrt (k:ℝ)*U (k:ℝ) z+
       (y-k)*sqrt ((k:ℝ)+1)*U ((k:ℝ)+1) z)|≤sqrt y*w*
        exp (-η*endDepth (log ((m:ℝ)+1)) (log y)):=
    le_of_not_gt fun h=>e1 ⟨k,kp,km,y,⟨lo,hi⟩,h⟩
  have g0:=simple k kp (by omega)
  have g1:=simple (k+1) (by omega) (by omega)
  have err1:=e (k+1) (by omega) (by omega)
  push_cast at err1
  exact integer_signs_control_cell (log ((m:ℝ)+1)) η w en wp k kp lo hi g0 g1
    (e k kp (by omega)) err1 seam

/-- The actual target set can be restricted to a countable collection
of physical queries without assuming a continuous modification. -/
def queriedInterpolationBad {Ω:Type*}(m:ℕ)(η w:ℝ)(U:ℝ→Ω→ℝ)(Q:Set ℝ):Set Ω :=
  {z|∃ k:ℕ,1≤k ∧ k≤m ∧ ∃ y∈Icc (k:ℝ) ((k:ℝ)+1),y∈Q ∧
     sqrt y*w*exp (-η*endDepth (log ((m:ℝ)+1)) (log y)) <
      |sqrt y*U y z-(((k:ℝ)+1-y)*sqrt (k:ℝ)*U (k:ℝ) z+
       (y-k)*sqrt ((k:ℝ)+1)*U ((k:ℝ)+1) z)|}

def queriedSoftWall {Ω:Type*}(m:ℕ)(η D:ℝ)(U:ℝ→Ω→ℝ)(Q:Set ℝ):Set Ω :=
  {z|∀y∈Icc 1 ((m:ℝ)+1),y∈Q→U y z≤D*exp (-η*endDepth (log ((m:ℝ)+1)) (log y))}

theorem signs_queried_escape_subset_local_errors {Ω:Type*}(m:ℕ)(mp:0<m)
    (η w:ℝ)(en:0≤η)(wp:0≤w)(G:ℕ→Ω→ℝ)(U:ℝ→Ω→ℝ)(Q:Set ℝ)
    (terminal:∀z,G (m+1) z=G m z):
    originalIntegerSigns m G \ queriedSoftWall m η ((2*exp (η*log 2)+1)*w) U Q ⊆
      integerCouplingBad m η w G U ∪ queriedInterpolationBad m η w U Q:=by
  intro z hz
  classical
  by_contra hb
  have e0:z∉integerCouplingBad m η w G U:=fun h=>hb (Or.inl h)
  have e1:z∉queriedInterpolationBad m η w U Q:=fun h=>hb (Or.inr h)
  apply hz.2
  intro y hy hQ
  obtain ⟨k,kp,km,lo,hi⟩:=physical_cell_cover mp hy
  have simple:∀l:ℕ,1≤l→l≤m+1→G l z≤0:=by
    intro l lp lm
    by_cases h:l≤m
    · exact hz.1 l lp h
    · have eq:l=m+1:=by omega
      rw [eq,terminal];exact hz.1 m mp le_rfl
  have e (l:ℕ)(lp:1≤l)(lm:l≤m+1):
      |sqrt (l:ℝ)*U (l:ℝ) z-G l z|≤sqrt (l:ℝ)*w*
        exp (-η*endDepth (log ((m:ℝ)+1)) (log (l:ℝ))):=
    le_of_not_gt fun h=>e0 ⟨l,lp,lm,h⟩
  have seam:|sqrt y*U y z-(((k:ℝ)+1-y)*sqrt (k:ℝ)*U (k:ℝ) z+
       (y-k)*sqrt ((k:ℝ)+1)*U ((k:ℝ)+1) z)|≤sqrt y*w*
        exp (-η*endDepth (log ((m:ℝ)+1)) (log y)):=
    le_of_not_gt fun h=>e1 ⟨k,kp,km,y,⟨lo,hi⟩,hQ,h⟩
  have g0:=simple k kp (by omega)
  have g1:=simple (k+1) (by omega) (by omega)
  have err1:=e (k+1) (by omega) (by omega)
  push_cast at err1
  exact integer_signs_control_cell (log ((m:ℝ)+1)) η w en wp k kp lo hi g0 g1
    (e k kp (by omega)) err1 seam

#print axioms signs_queried_escape_subset_local_errors
#print axioms signs_escape_subset_local_errors
end KiwiLean.R007.Gaussian
