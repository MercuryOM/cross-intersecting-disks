import RearBound
namespace G
noncomputable section
variable {A B C S u v c w x y z t : ℝ}
set_option maxHeartbeats 1600000
theorem east (h : Base A B C S) (e : C < B) (p : Rear A B C S u v) (q : Front A B C S c w)
    (kinkOK : Etest A B C S u v c w) (m : Miss A B C S u v t x y z)
    (front : c*x+w*y < t) : False := by
  have sa : A ≤ S := by nlinarith [h.cs,h.ab,h.c,h.s]
  have sa' : S*A ≥ A^2 := by nlinarith [h.a]
  have up := p.up; have vp := p.vp; have cp := q.cp; have wp := q.wp
  have pc := h.c; have pa := h.a; have pb := h.b; have ps := h.s0
  have pos := m.t0
  let j := M u v c w
  let a := slopeE u v c w
  have ap : 0 < a := by unfold a slopeE; positivity
  obtain ⟨k1,k2⟩ : j=v*a-u ∧ j=c-w*a := kink p q
  have k0 : A^2-B^2=k B := by unfold k; linarith [h.ab]
  obtain ⟨d,ball,bd⟩ := rayBound (a:=a) (l:=C*j-B) sa' pos.le m.tb
    (by rw [mul_comm a]; exact kinkOK : (a*B)^2+((k B+C*B*j)/S)^2 ≤ A^2)
    (by rw [mul_div_cancel₀ _ ps.ne']; linarith)
  rcases le_total x (j*t) with l|l
  · let r := (x+u*t)/v
    have er : v*r=x+u*t := mul_div_cancel₀ _ vp.ne'
    apply (outsideLine m.eq p.uv (mul_nonneg vp.le m.y0) m.rear er).not_ge
    rcases le_total r 0 with zr|zr
    · obtain ⟨a',o,g,b,f,z1⟩ := rearLine h p m er
      exact below b zr m.z0 (mul_pos ps vp) a' f (by simp : (0:ℝ)^2+A^2 ≤ A^2) z1
        (by linarith only [mul_le_mul_of_nonneg_left sa' vp.le])
    have upper : r ≤ a*t := by
      apply le_of_mul_le_mul_left _ vp
      linarith only [l,er,congrArg (· * t) k1]
    have line : S*z ≤ (A^2-(B+C*u)*t)+(C*v)*r := by linarith only [m.side,congrArg (· * C) er]
    apply below zr upper m.z0 ps line (by simp : (0:ℝ)^2+A^2 ≤ A^2) ball
    · linarith [show 0 ≤ (B+C*u)*t by positivity]
    linarith only [bd,congrArg (· * (C*t)) k1]
  let r := (x-c*t)/w
  have er : w*r=x-c*t := mul_div_cancel₀ _ wp.ne'
  have ef : w*r=x+(-c)*t := by linarith
  apply (outsideLine m.eq (show (-c)^2+w^2=1 by simpa using q.cw)
    (mul_nonneg wp.le m.y0) (by linarith) ef).not_ge
  have low : -(a*t) ≤ r := by
    apply le_of_mul_le_mul_left _ wp
    linarith only [l,er,congrArg (· * t) k2]
  let b := w/c
  have ec : c*b=w := mul_div_cancel₀ _ cp.ne'
  have high : r ≤ b*t := by
    apply le_of_mul_le_mul_left _ (mul_pos cp wp)
    linarith only [congrArg (· * c) er,congrArg (· * (w*t)) ec,congrArg (· * t) q.cw,
      front,mul_nonneg wp.le m.y0]
  let g := k B*S+2*A*B*C
  have f : c*B+w*(b*B)=F A B C S := by
    apply mul_left_cancel₀ cp.ne'
    linarith only [congrArg (· * (w*B)) ec,congrArg (· * B) q.cw,q.val]
  have ball' : (b*B)^2+g^2 ≤ A^2 := by
    have d' : b*B=w*F A B C S := by
      linarith only [congrArg (· * b) q.val,congrArg (· * F A B C S) ec]
    rw [d',mul_pow]
    unfold g
    linarith only [h.funit,h.ab,congrArg (· * F A B C S ^ 2) q.cw,congrArg (· ^ 2) q.val]
  have z' : S*g=k B+C*F A B C S := by
    unfold g F; linear_combination k B*h.cs
  obtain ⟨d',disk,h'⟩ := rayBound (l:=C*c+C*w*b-B) sa' pos.le m.tb ball'
    (by linarith only [k0,z',congrArg (· * C) f])
  have line : S*z ≤ (A^2+(C*c-B)*t)+(C*w)*r := by linarith only [m.side,congrArg (· * C) er]
  apply below low high m.z0 ps line (by rw [neg_sq]; exact ball : (-(a*t))^2+d^2 ≤ A^2) disk
  · linarith only [bd,congrArg (· * (C*t)) k2]
  linarith only [h']
end
end G
