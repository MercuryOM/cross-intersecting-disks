import Small
namespace G.Elem
theorem radial (a t u : ℝ) (ha : 1 ≤ a) (hu : 0 ≤ u) (h : u^2 = a^2*(1+t^2)-1) :
    a*t ≤ u := by
  apply le_of_sq_le_sq _ hu
  rw [mul_pow,h]
  linarith only [pow_le_pow_left₀ (by norm_num) ha 2]

theorem chord (x y a b t : ℝ) (hx : x^2+y^2 ≤ 1) (ha : a^2+b^2 ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ((1-t)*x+t*a)^2+((1-t)*y+t*b)^2 ≤ 1 := by
  rw [add_comm ((1-t)*x),add_comm ((1-t)*y)]
  refine (G.mix a x b y t ht hu).trans ?_
  simpa using add_le_add (mul_le_mul_of_nonneg_left ha ht)
    (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hu))
end G.Elem
