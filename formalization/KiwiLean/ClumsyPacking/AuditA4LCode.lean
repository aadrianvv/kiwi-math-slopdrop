import KiwiLean.ClumsyPacking.AuditA4L

namespace KiwiLean.AuditA4

def rawCode (a : ℕ) : Point →+ ℤ where
  toFun p := p.1-((a:ℤ)+1)*p.2
  map_zero' := by simp
  map_add' p q := by simp [Prod.fst_add,Prod.snd_add]; ring

def halfQ (a b : ℕ) := (a+1)*b+a
def ellMod (a b : ℕ) := 2*halfQ a b+1
def ellCode (a b : ℕ) : Point →+ ZMod (ellMod a b) :=
  (Int.castAddHom _).comp (rawCode a)

theorem ell_code_window (a b : ℕ) {p : Point} (hp : p∈ell a b) :
    -( (a:ℤ)+1)*b ≤ rawCode a p ∧ rawCode a p≤a := by
  change _ ≤ p.1-((a:ℤ)+1)*p.2 ∧ p.1-((a:ℤ)+1)*p.2≤a
  rcases mem_ell.mp hp with ⟨⟨hx,hx'⟩,hy⟩|⟨hx,hy,hy'⟩
  · rw [hy,mul_zero,sub_zero]
    exact ⟨by nlinarith [Nat.cast_nonneg (α:=ℤ) a,Nat.cast_nonneg (α:=ℤ) b],hx'⟩
  · rw [hx,zero_sub]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hy' (show (0:ℤ)≤(a:ℤ)+1 by positivity)]
    · nlinarith [mul_nonneg (show (0:ℤ)≤(a:ℤ)+1 by positivity) (show (0:ℤ)≤p.2 by omega),
        Nat.cast_nonneg (α:=ℤ) a]

theorem rawCode_injOn (a b : ℕ) : Set.InjOn (rawCode a) (ell a b : Set Point) := by
  intro p hp q hq h
  change p.1-((a:ℤ)+1)*p.2=q.1-((a:ℤ)+1)*q.2 at h
  rcases mem_ell.mp hp with ⟨⟨px,px'⟩,py⟩|⟨px,py,py'⟩ <;>
    rcases mem_ell.mp hq with ⟨⟨qx,qx'⟩,qy⟩|⟨qx,qy,qy'⟩
  · apply Prod.ext _ (py.trans qy.symm)
    simpa [py,qy] using h
  · rw [py,qx] at h
    nlinarith [mul_le_mul_of_nonneg_left qy (show (0:ℤ)≤(a:ℤ)+1 by positivity),Nat.cast_nonneg (α:=ℤ) a]
  · rw [px,qy] at h
    nlinarith [mul_le_mul_of_nonneg_left py (show (0:ℤ)≤(a:ℤ)+1 by positivity),Nat.cast_nonneg (α:=ℤ) a]
  · apply Prod.ext (px.trans qx.symm)
    rw [px,qx] at h
    apply mul_left_cancel₀ (a:=((a:ℤ)+1)) (by positivity)
    linarith

theorem ellCode_injOn (a b : ℕ) : Set.InjOn (ellCode a b) (ell a b : Set Point) := by
  intro p hp q hq h
  have P := ell_code_window a b hp
  have Q := ell_code_window a b hq
  change ((rawCode a p:ℤ):ZMod (ellMod a b))=((rawCode a q:ℤ):ZMod (ellMod a b)) at h
  have H := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have E : (((ellMod a b):ℕ):ℤ) = 2*(((a:ℤ)+1)*(b:ℤ)+(a:ℤ))+1 := by
    unfold ellMod halfQ
    push_cast
    ring
  have hAbs : |rawCode a q-rawCode a p| < (ellMod a b:ℤ) := by
    rw [abs_lt,E]
    have H₀ := mul_nonneg (show (0:ℤ)≤(a:ℤ)+1 by positivity) (Nat.cast_nonneg (α:=ℤ) b)
    constructor <;> linarith
  have HA : (rawCode a q-rawCode a p).natAbs < (ellMod a b:ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    have h' : (↑(rawCode a q-rawCode a p).natAbs:ℤ) < (ellMod a b:ℤ) := by
      simpa only [Int.natCast_natAbs] using hAbs
    exact_mod_cast h'
  exact rawCode_injOn a b hp hq (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs H HA)).symm

theorem positive_code_diff (a b t : ℕ) (ht : t≤halfQ a b) :
    ∃ p∈ell a b, ∃ q∈ell a b, rawCode a p-rawCode a q=(t:ℤ) := by
  have hA : 0<a+1 := by omega
  have hI : t%(a+1)≤a := by have H := Nat.mod_lt t hA; omega
  have hJ : t/(a+1)≤b := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hA).mpr
    unfold halfQ at ht
    calc
      t ≤ (a+1)*b+a := ht
      _ < (b+1)*(a+1) := by nlinarith
  refine ⟨((t%(a+1):ℕ),0),ell_hor a b _ hI,(0,(t/(a+1):ℕ)),ell_ver a b _ hJ,?_⟩
  change ((t%(a+1):ℕ):ℤ)-((a:ℤ)+1)*0 - (0-((a:ℤ)+1)*(t/(a+1):ℕ))=t
  have HE := Nat.mod_add_div t (a+1)
  have HE' : ((t%(a+1):ℕ):ℤ)+((a:ℤ)+1)*(t/(a+1):ℕ)=t := by exact_mod_cast HE
  linarith

theorem ellCode_difference_surj (a b : ℕ) (z : ZMod (ellMod a b)) :
    ∃ p∈ell a b, ∃ q∈ell a b, ellCode a b p-ellCode a b q=z := by
  let : NeZero (ellMod a b) := ⟨by unfold ellMod; omega⟩
  have hz := ZMod.natAbs_valMinAbs_le z
  have hhalf : ellMod a b/2=halfQ a b := by unfold ellMod; omega
  rw [hhalf] at hz
  obtain ⟨p,hp,q,hq,h⟩ := positive_code_diff a b _ hz
  have E : ((rawCode a p-rawCode a q:ℤ):ZMod (ellMod a b))=(z.valMinAbs.natAbs:ZMod (ellMod a b)) := by
    rw [h,Int.cast_natCast]
  have H := ZMod.natCast_natAbs_valMinAbs z
  split_ifs at H
  · exact ⟨p,hp,q,hq,by
      change ((rawCode a p:ℤ):ZMod (ellMod a b))-((rawCode a q:ℤ):ZMod (ellMod a b))=z
      rw [←Int.cast_sub,E,H]⟩
  · exact ⟨q,hq,p,hp,by
      change ((rawCode a q:ℤ):ZMod (ellMod a b))-((rawCode a p:ℤ):ZMod (ellMod a b))=z
      rw [←neg_sub,←Int.cast_sub,E,H,neg_neg]⟩

#print axioms ellCode_injOn
#print axioms ellCode_difference_surj
end KiwiLean.AuditA4
