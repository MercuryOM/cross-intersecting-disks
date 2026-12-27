import Layout
namespace G
noncomputable section
structure SectionData (m C S s x y h R r : ℝ) : Prop where
  p : Params m C S
  pos : 0 < s
  le : s ≤ m
  y0 : 0 ≤ y
  h0 : 0 ≤ h
  R0 : 0 ≤ R
  r0 : 0 < r
  xy : R^2 = x^2+y^2
  ht : R^2+h^2=r^2
  rs : r^2 = 1+s^2
  hit : m*s-1 ≤ rad m*(C*x-S*h)

variable {m C S s x y h R r : ℝ}
theorem slope {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hs : 0 ≤ s) :
    (a*s-1)/rad a ≤ (b*s-1)/rad b := by
  have hb := ha.trans hab
  have ab : rad a ≤ rad b := by
    apply (sq_le_sq₀ (rad_pos _).le (rad_pos _).le).mp
    rw [rad_sq,rad_sq]; nlinarith
  have h : a*rad b ≤ b*rad a := by
    apply (sq_le_sq₀ (mul_nonneg ha (rad_pos _).le) (mul_nonneg hb (rad_pos _).le)).mp
    rw [mul_pow,mul_pow,rad_sq,rad_sq]; nlinarith
  rw [div_le_div_iff₀ (rad_pos _) (rad_pos _)]
  linarith [mul_le_mul_of_nonneg_right h hs]

theorem halfWidth (d : SectionData m C S s x y h R r) :
    s^2-1 ≤ r*(C*x-S*h) := by
  have e : r = rad s := (sq_eq_sq₀ d.r0.le (rad_pos _).le).mp (d.rs.trans (rad_sq _).symm)
  rw [e,mul_comm,← div_le_iff₀ (rad_pos s),sq]
  exact (slope d.pos.le d.le d.pos.le).trans ((div_le_iff₀ (rad_pos m)).mpr (by rw [mul_comm _ (rad m)]; exact d.hit))

theorem smallBound (p : Params m C S) (hm : 1 ≤ m) :
    C ≤ 58/100 ∧ 81/100 ≤ S ∧ C^2 ≤ 1/3 := by
  have a : C^2 ≤ 1/3 := p.bound.trans (max_le le_rfl (by
    rw [div_le_iff₀ (by positivity)]; nlinarith))
  exact ⟨by nlinarith,by nlinarith [p.unit,p.s],a⟩
theorem lowWidth (d : SectionData m C S s x y h R r) (hm : 1 ≤ m) :
    s-1 ≤ rad 1*(C*x-S*h) := by
  have t := (slope (by norm_num : (0:ℝ) ≤ 1) hm d.pos.le).trans
    (show (m*s-1)/rad m ≤ C*x-S*h by rw [div_le_iff₀ (rad_pos _),mul_comm _ (rad m)]; exact d.hit)
  rw [div_le_iff₀ (rad_pos _),one_mul,mul_comm _ (rad 1)] at t
  exact t

set_option maxHeartbeats 1800000
theorem smallFront (d : SectionData m C S s x y h R r) (hm : 1 ≤ m) (hx : 0 ≤ x) :
    2*s^2 ≤ R^2+C*x*R := by
  obtain ⟨hc,hs,hc2⟩ := smallBound d.p hm
  have H := d.h0
  have X : x ≤ R := by nlinarith [d.xy,d.R0,sq_nonneg y]
  have cp := d.p.c
  have T := d.ht
  have V := d.rs
  have sp := d.pos
  have R0 := d.R0
  have r0 := d.r0
  have ps : 0 < S := by linarith
  have rR : R ≤ r := by nlinarith
  have cx := mul_le_mul_of_nonneg_left X cp
  have hW := halfWidth d
  by_cases a : S*h ≤ C*x
  · have ch : h ≤ C*r := by
      have e := pow_le_pow_left₀ (mul_nonneg ps.le H) (a.trans cx) 2
      rw [mul_pow,mul_pow] at e
      nlinarith only [e,H, mul_nonneg cp r0.le,congrArg (fun v => v*h^2) d.p.unit,
        congrArg (fun v => C^2*v) T]
    have g : 2*R*(r-R) ≤ h^2 := by nlinarith [sq_nonneg (r-R)]
    have z : C*x*(r-R) ≤ C*h^2/2 := by
      linarith [mul_le_mul_of_nonneg_right cx (sub_nonneg.mpr rR),mul_le_mul_of_nonneg_left g cp]
    have bnd : (1+C/2)*h ≤ S*r := by
      have g1 : (1+C/2)*C ≤ S := by nlinarith
      linarith [mul_le_mul_of_nonneg_left ch (show 0 ≤ 1+C/2 by positivity),
        mul_le_mul_of_nonneg_right g1 r0.le]
    linarith [mul_le_mul_of_nonneg_right bnd H]
  have k : 1 ≤ rad 1*S := by
    have : 14/10 ≤ rad 1 := by nlinarith [rad_pos 1,rad_sq 1]
    nlinarith
  let u := C*x/S
  have u0 : 0 ≤ u := by unfold u; positivity
  have eq : u*S = C*x := div_mul_cancel₀ _ ps.ne'
  have uR : u ≤ R := by
    apply le_of_mul_le_mul_right _ ps
    nlinarith
  have le : u^2 ≤ C*x*R := by
    have q : u ≤ S*R := by
      apply le_of_mul_le_mul_right _ ps
      linarith [mul_le_mul_of_nonneg_right (show C ≤ S^2 by nlinarith) R0]
    linarith [mul_le_mul_of_nonneg_left q u0,congrArg (fun v => v*R) eq]
  have hh : h-u ≤ 1-s := by
    have ge : 0 ≤ h-u := by nlinarith
    linarith [lowWidth d hm,mul_le_mul_of_nonneg_right k ge,congrArg (fun v => rad 1*v) eq]
  have hu : h ≤ 1 := by
    by_contra! gt
    have : R < s := by nlinarith
    linarith
  rcases le_total u s with h1 | h1
  · nlinarith [mul_le_mul_of_nonneg_right hh (add_nonneg H u0),
      mul_le_mul_of_nonneg_left (show h+u ≤ 1+s by linarith) (show 0 ≤ 1-s by nlinarith)]
  nlinarith
end
end G

