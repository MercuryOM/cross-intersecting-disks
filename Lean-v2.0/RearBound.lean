import Formula
namespace G
noncomputable section
set_option maxHeartbeats 1000000
variable {A B C S u v x y z t r : ℝ}
theorem below {a b p q d j l : ℝ} (lo : a ≤ r) (hi : r ≤ b) (hz : 0 ≤ z) (hd : 0 < d)
    (line : d*z ≤ j+l*r) (x0 : a^2+p^2 ≤ A^2) (x1 : b^2+q^2 ≤ A^2)
    (y0 : j+l*a ≤ d*p) (y1 : j+l*b ≤ d*q) : r^2+z^2 ≤ A^2 := by
  obtain ⟨f,g,h,e⟩ := combi lo hi
  have i : z ≤ (1-f)*p+f*q := by
    apply le_of_mul_le_mul_left _ hd
    rw [e] at line
    linarith only [line,mul_le_mul_of_nonneg_left y0 (sub_nonneg.mpr h),mul_le_mul_of_nonneg_left y1 g]
  rw [e,add_comm ((1-f)*a)]
  linarith only [mix b a q p f g h,blend x0 x1 (sub_nonneg.mpr h) g (by ring),
    pow_le_pow_left₀ hz i 2]

theorem rayBound {d j l a p : ℝ} (h0 : d*A ≥ j) (ht : 0 ≤ t) (ht' : t ≤ B)
    (ball : (a*B)^2+p^2 ≤ A^2) (line : j+l*B ≤ d*p) :
    ∃ w, (a*t)^2+w^2 ≤ A^2 ∧ j+l*t ≤ d*w := by
  obtain ⟨f,g,h,e⟩ := combi ht ht'
  refine ⟨(1-f)*A+f*p,?_,?_⟩
  · have h' := mix (a*B) 0 p A f g h
    have i : a*t=f*(a*B)+(1-f)*0 := by rw [e]; ring
    rw [i]
    linarith only [h',mul_le_mul_of_nonneg_left ball g]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left line g,mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr h)]

structure Miss (A B C S u v t x y z : ℝ) : Prop where
  t0 : 0 < t
  tb : t ≤ B
  y0 : 0 ≤ y
  z0 : 0 ≤ z
  eq : x^2+y^2+z^2=A^2+t^2
  side : S*z ≤ A^2+C*x-B*t
  rear : v*y < t+u*x

theorem outsideLine (eq : x^2+y^2+z^2=A^2+t^2) (uv : u^2+v^2=1)
    (le : 0 ≤ v*y) (lt : v*y < t+u*x) (e : v*r=x+u*t) :
    A^2 < r^2+z^2 := by
  apply lt_of_mul_lt_mul_left _ (sq_nonneg v)
  have g : (v*y)^2 < (t+u*x)^2 := by nlinarith
  have i : v^2*(r^2+z^2)-v^2*A^2 = (t+u*x)^2-(v*y)^2 := by
    rw [mul_add,← mul_pow,e]
    linear_combination (t^2-x^2)*uv + v^2*eq
  linarith

theorem rearLine (h : Base A B C S) (p : Rear A B C S u v) (m : Miss A B C S u v t x y z)
    (e : v*r=x+u*t) :
    S*v*z ≤ v*A^2+(C+B*u)*r ∧
    ∃ l q, l ≤ r ∧ l^2+q^2 ≤ A^2 ∧ v*A^2+(C+B*u)*l ≤ S*v*q := by
  have := p.up; have := p.vp; have := h.b; have := h.a; have := h.c; have := h.s0
  have pos : 0 < C+B*u := by positivity
  have low : 0 ≤ v*t+u*r := by
    apply le_of_mul_le_mul_left _ p.vp
    linarith only [m.rear, mul_nonneg p.vp.le m.y0,congrArg (· * t) p.uv,congrArg (· * u) e]
  have side : S*z ≤ A^2+C*v*r-(B+C*u)*t := by
    linarith only [m.side,congrArg (· * C) e]
  have li : S*v*z ≤ v*A^2+(C+B*u)*r := by
    linarith only [mul_le_mul_of_nonneg_left side p.vp.le,
      mul_nonneg (show 0 ≤ B+C*u by positivity) low,congrArg (· * (C*r)) p.uv]
  refine ⟨li,?_⟩
  rcases p.branch with ⟨_,a,b⟩|⟨_,d⟩
  · have l : C+B*u=A*v := by
      rw [a,b]; linear_combination -C*h.ab
    rw [l] at li pos
    refine ⟨-A,0,le_of_mul_le_mul_left ?_ pos,by simp,?_⟩
    · linarith only [li,mul_nonneg (mul_pos h.s0 p.vp).le m.z0]
    rw [l]; exact le_of_eq (by ring)
  let j := k B*S-2*A*B*C
  have low' : -v*D A B C S ≤ r := by
    apply le_of_mul_le_mul_left _ p.up
    linarith only [low,congrArg (· * v) d,mul_le_mul_of_nonneg_left m.tb p.vp.le]
  refine ⟨_,j,low',?_,?_⟩
  · have g := h.dunit
    change D A B C S ^ 2 + j^2 = 1 at g
    linarith only [congrArg (· ^ 2) d,g,h.ab,congrArg (· * D A B C S ^ 2) p.uv]
  have i : C*D A B C S + S*j = k B := by
    unfold D j; linear_combination k B*h.cs
  have eq : A^2-B^2=k B := by unfold k; linarith [h.ab]
  linarith only [congrArg (· * v) i,congrArg (· * v) eq,congrArg (· * (B*v)) d]
end
end G
