import Core
namespace G
theorem mix (x y u v t : ℝ) (h : 0 ≤ t) (k : t ≤ 1) : (t*x+(1-t)*y)^2 + (t*u+(1-t)*v)^2 ≤ t*(x^2+u^2)+(1-t)*(y^2+v^2) := by
  have ht : 0 ≤ 1 - t := by linarith
  have hnn : 0 ≤ t * (1 - t) * ((x - y) ^ 2 + (u - v) ^ 2) := by positivity
  have heq :
      t * (x ^ 2 + u ^ 2) + (1 - t) * (y ^ 2 + v ^ 2) -
        ((t * x + (1 - t) * y) ^ 2 + (t * u + (1 - t) * v) ^ 2) =
      t * (1 - t) * ((x - y) ^ 2 + (u - v) ^ 2) := by ring
  linarith

theorem pair (a b k : ℝ) (hk : k ≤ 1) : k*(a+b)^2 ≤ a^2+b^2+2*(2*k-1)*a*b := by nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (a - b))]

theorem axis (S C h : ℝ) (hs : 98/100 < S) (hc : C < 175/1000) (hh : h < 42/100) : h+C < S^3 := by
  have hs0 : 0 < S := by linarith
  have h2 : (98/100)^2 < S^2 := by nlinarith
  have h3 : (98/100)^3 < S^3 := by nlinarith [mul_lt_mul_of_pos_right h2 hs0]
  linarith

theorem gap (k : ℝ) (h : 1/3 ≤ k) (h' : k < 1) : 1-k ≤ 3/4*(1-k^2) := by nlinarith

end G

