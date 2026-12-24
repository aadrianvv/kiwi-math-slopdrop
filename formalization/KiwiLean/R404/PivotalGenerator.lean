import KiwiLean.R398.CardyTip

/-! # The angular weight for a marked pivotal site

The driving tip is the mark at zero. The other three marks have the
same offsets as in the two Cardy tests. The product of six half-angle
sines to the power 1/3 is an eigenfunction of the radial generator at
eigenvalue 5/4. We also compute the drift of its fractional powers.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real KiwiLean.R398.Arm.Transform.Stop.Cardy

def chord (x : ℝ) := sin (x/2)
def slope (x : ℝ) := cot (x/2)
def logChord (x : ℝ) := log (chord x)

structure Apart (z : Triple) : Prop where
  left : 0 < chord (z 0)
  middle : 0 < chord (z 1)
  right : 0 < chord (z 2)
  first : 0 < chord (z 1-z 0)
  last : 0 < chord (z 2-z 1)
  outer : 0 < chord (z 2-z 0)

def logMass (z : Triple) :=
  (logChord (z 0)+logChord (z 1)+logChord (z 2)+logChord (z 1-z 0)+
    logChord (z 2-z 1)+logChord (z 2-z 0))/3

def mass (p : ℝ) (z : Triple) := exp (p*logMass z)

def motion (z v : Triple) :=
  (B z * v 0 + C z * v 1 + D z * v 2 +
    slope (z 1-z 0)*(v 1-v 0) + slope (z 2-z 1)*(v 2-v 1) +
    slope (z 2-z 0)*(v 2-v 0))/6

def cost (z : Triple) := (3+B z^2+C z^2+D z^2)/12
def firstTip (p : ℝ) (z : Triple) := -(p*k z) * mass p z
def secondTip (p : ℝ) (z : Triple) := ((p*k z)^2 - p*cost z) * mass p z
def transport (p : ℝ) (z : Triple) := p * motion z (field z) * mass p z

theorem mass_pos (p : ℝ) (z : Triple) : 0 < mass p z := exp_pos _

theorem chord_identity {x y : ℝ} (xp : 0 < chord x) (yp : 0 < chord y)
    (diff : 0 < chord (y-x)) :
    slope (y-x)*(slope y-slope x) = -(1+slope x*slope y) := by
  unfold chord at *
  simp only [slope,cot_eq_cos_div_sin]
  field_simp
  rw [sub_div,sin_sub,cos_sub]
  ring

theorem motion_field {z : Triple} (h : Apart z) :
    motion z (field z) = (B z^2+C z^2+D z^2-3-B z*C z-C z*D z-B z*D z)/6 := by
  have ab := chord_identity h.left h.middle h.first
  have bc := chord_identity h.middle h.right h.last
  have ac := chord_identity h.left h.right h.outer
  unfold motion B C D field
  unfold slope at *
  rw [ab,bc,ac]
  ring

theorem generator {z : Triple} (h : Apart z) (p : ℝ) :
    3*secondTip p z + transport p z =
      -(5*p/4 + 3*p*(1-p)*k z^2)*mass p z := by
  unfold secondTip transport
  rw [motion_field h]
  unfold k cost
  ring

theorem eigenvalue {z : Triple} (h : Apart z) :
    3*secondTip 1 z + transport 1 z = -(5/4)*mass 1 z := by
  rw [generator h]
  ring

theorem deriv_logChord {x : ℝ} (hx : 0 < chord x) :
    HasDerivAt logChord (slope x/2) x := by
  apply ((((hasDerivAt_id' x).div_const 2).sin).log hx.ne').congr_deriv
  simp only [slope,cot_eq_cos_div_sin]
  ring

theorem deriv_logMass {f : ℝ → Triple} {v : Triple} {t : ℝ}
    (h : Apart (f t)) (d : ∀ i, HasDerivAt (fun x => f x i) (v i) t) :
    HasDerivAt (fun x => logMass (f x)) (motion (f t) v) t := by
  have a := (deriv_logChord h.left).comp t (d 0)
  have b := (deriv_logChord h.middle).comp t (d 1)
  have c := (deriv_logChord h.right).comp t (d 2)
  have ab := (deriv_logChord h.first).comp t ((d 1).sub (d 0))
  have bc := (deriv_logChord h.last).comp t ((d 2).sub (d 1))
  have ac := (deriv_logChord h.outer).comp t ((d 2).sub (d 0))
  apply (((((a.add b).add c).add ab).add bc).add ac |>.div_const 3).congr_deriv
  simp only [motion,B,C,D,field,slope]
  ring

theorem deriv_mass {f : ℝ → Triple} {v : Triple} {t : ℝ}
    (h : Apart (f t)) (d : ∀ i, HasDerivAt (fun x => f x i) (v i) t) (p : ℝ) :
    HasDerivAt (fun x => mass p (f x)) (p*motion (f t) v * mass p (f t)) t := by
  apply (((deriv_logMass h d).const_mul p).exp).congr_deriv
  rw [mass,mul_comm]

theorem deriv_transport {z : Triple} (h : Apart z) (p : ℝ) :
    HasDerivAt (fun t : ℝ => mass p (z + t • field z)) (transport p z) 0 := by
  have d (i : Fin 3) : HasDerivAt (fun t : ℝ => (z + t • field z) i) (field z i) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (field z i)).const_add (z i))
  have a : Apart (z + (0:ℝ) • field z) := by simpa
  simpa only [zero_smul,add_zero,transport] using
    (deriv_mass (f := fun t => z + t • field z) a d p)

theorem deriv_first {z : Triple} {t : ℝ} (h : Apart (shift z t)) (p : ℝ) :
    HasDerivAt (fun x => mass p (shift z x)) (firstTip p (shift z t)) t := by
  have d (i : Fin 3) : HasDerivAt (fun x => shift z x i) ((-1 : Triple) i) t := by
    simp_rw [shift_coordinate,Pi.neg_apply,Pi.one_apply]
    exact (hasDerivAt_id' t).const_sub _
  apply (deriv_mass (f := shift z) h d p).congr_deriv
  simp only [firstTip,motion,k,Pi.neg_apply,Pi.one_apply]
  ring

theorem deriv_slope {x : ℝ} (h : 0 < chord x) :
    HasDerivAt slope (-(1+slope x^2)/2) x := by
  have d := (hasDerivAt_id' x).div_const 2
  unfold slope
  simp only [cot_eq_cos_div_sin]
  apply (d.cos.div d.sin h.ne').congr_deriv
  unfold chord at h
  field_simp
  nlinarith only [sin_sq_add_cos_sq (x/2)]

theorem deriv_second {z : Triple} {t : ℝ} (h : Apart (shift z t))
    (p : ℝ) :
    HasDerivAt (fun x => firstTip p (shift z x)) (secondTip p (shift z t)) t := by
  have q (i : Fin 3) (a : 0 < chord (shift z t i)) :
      HasDerivAt (fun x => field (shift z x) i) ((1+field (shift z t) i ^ 2)/2) t := by
    have d : HasDerivAt (fun x => shift z x i) (-1) t := by
      simp_rw [shift_coordinate]
      exact (hasDerivAt_id' t).const_sub _
    apply ((deriv_slope a).comp t d).congr_deriv
    unfold slope field
    ring
  have d : HasDerivAt (fun x => k (shift z x)) (cost (shift z t)) t := by
    apply ((((q 0 h.left).add (q 1 h.middle)).add (q 2 h.right)).div_const 6).congr_deriv
    unfold cost B C D
    ring
  apply (((d.const_mul p).neg).mul (deriv_first h p)).congr_deriv
  simp only [firstTip,secondTip,Pi.neg_apply]
  ring

#print axioms eigenvalue
#print axioms deriv_transport
#print axioms deriv_second
end KiwiLean.R404.Triangular.PivotalAngle
