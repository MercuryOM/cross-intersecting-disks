import RearBound
namespace G
noncomputable section
variable {A B C S u v x y z t : ℝ}
set_option maxHeartbeats 1600000
theorem spaceLine (h : Base A B C S) (p : Rear A B C S u v) {g L : ℝ}
    (gp : 0 < g) (lp : 0 ≤ L) (le : L*(B*v+A*u)=B*g)
    (t1 : A^2*(1+(v*L)^2) ≤ (S+(C+B*u)*L)^2)
    (t2 : A*C*v+k B*(1+g^2) ≤ 2*A*S*g+A*C*v*g^2+C*u*B*(1+g^2))
    (m : Miss A B C S u v t x y z) (front : B*(x+v*g*z) < (A*v-B*u)*t) : False := by
  have up := p.up; have vp := p.vp; have pc := h.c; have pa := h.a; have pb := h.b; have ps := h.s0
  let r := (x+u*t)/v
  have er : v*r=x+u*t := mul_div_cancel₀ _ vp.ne'
  apply (outsideLine m.eq p.uv (mul_nonneg vp.le m.y0) m.rear er).not_ge
  have f : B*(r+g*z) ≤ A*t := by
    apply le_of_mul_le_mul_left _ vp
    linarith only [front,congrArg (· * B) er]
  have right : r+g*z ≤ A := by
    apply le_of_mul_le_mul_left _ pb
    linarith [mul_le_mul_of_nonneg_left m.tb pa.le]
  let a := A*(1-g^2)/(1+g^2)
  let b := 2*A*g/(1+g^2)
  have eq : a+g*b=A := by unfold a b; field_simp; ring
  have unit : a^2+b^2 ≤ A^2 := by
    apply le_of_eq; unfold a b; field_simp; ring
  rcases le_total a r with hi|hi
  · exact below hi (by nlinarith [m.z0] : r ≤ A) m.z0 gp
      (by linarith : g*z ≤ A+(-1)*r) unit (by simp : A^2+(0:ℝ)^2 ≤ A^2)
      (by linarith) (by linarith)
  let d := S+(C+B*u)*L
  have pd : 0 < d := by unfold d; positivity
  let q := A^2/d
  let o := -v*L*q
  have dq : d*q=A^2 := mul_div_cancel₀ _ pd.ne'
  have ball : o^2+q^2 ≤ A^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pd)
    have key := congrArg (· ^ 2) dq
    change A^2*(1+(v*L)^2) ≤ d^2 at t1
    unfold o
    linarith only [congrArg (· * (1+(v*L)^2)) key,mul_le_mul_of_nonneg_left t1 (sq_nonneg A)]
  have z0 : S*q+(C+B*u)*L*q=A^2 := by unfold d at dq; linarith
  rcases le_total r o with lo|lo
  · obtain ⟨line,l,z',ge,ball',gl⟩ := rearLine h p m er
    apply below ge lo m.z0 (mul_pos ps vp) line ball' ball gl
    unfold o; linarith only [congrArg (· * v) z0]
  let j := B+C*u
  have jp : 0 < j := by unfold j; positivity
  have side : S*z ≤ A^2+C*v*r-j*t := by
    unfold j; linarith only [m.side,congrArg (· * C) er]
  have line : (A*S+j*B*g)*z ≤ A^3+(A*C*v-j*B)*r := by
    linarith only [mul_le_mul_of_nonneg_left side pa.le,mul_le_mul_of_nonneg_left f jp.le]
  apply below lo hi m.z0 (by positivity : 0 < A*S+j*B*g) line ball unit
  · apply le_of_eq
    unfold o j
    linear_combination -A*z0 + (B+C*u)*q*le - A*C*L*q*p.uv
  have k0 : A^2-B^2=k B := by unfold k; linarith [h.ab]
  have aux : k B-C*u*B+C*v*a ≤ S*b := by
    unfold a b
    field_simp
    linarith only [t2]
  unfold j
  linarith only [mul_le_mul_of_nonneg_left aux pa.le,congrArg (· * A) k0,congrArg (· * ((B+C*u)*B)) eq]
end
end G
