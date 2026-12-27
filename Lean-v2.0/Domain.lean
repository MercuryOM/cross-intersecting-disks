import Layout
namespace G
noncomputable section
def dc : ℝ := 998556/1001444
def ds : ℝ := 76000/1001444
structure Base (A B C S : ℝ) : Prop where
  a : 0 < A
  b : 0 < B
  c : 0 ≤ C
  s : 0 ≤ S
  ab : A^2+B^2=1
  cs : C^2+S^2=1
  ba : B ≤ A
  small : 1/3 ≤ B
  bound : C^2 ≤ max (1/3) (1-2*B^2)
structure Band (A B C S : ℝ) : Prop extends Base A B C S where
  close : B*dc-A*ds ≤ C
variable {A B C S : ℝ}
theorem Base.b1 (h : Base A B C S) : B ≤ 1 := by nlinarith [h.ab,sq_nonneg A]
theorem Base.a1 (h : Base A B C S) : A ≤ 1 := by nlinarith [h.ab,sq_nonneg B]
theorem Base.cl (h : Base A B C S) : C < A := by
  have : C^2 < A^2 := h.bound.trans_lt (max_lt (by nlinarith [h.ab,h.ba,h.b])
    (by nlinarith [h.ab,h.b]))
  nlinarith [h.a]
theorem Base.sp (h : Base A B C S) : B < S := by
  nlinarith [h.ab,h.cs,h.cl,h.a,h.c,h.s]
theorem Base.s0 (h : Base A B C S) : 0 < S := h.b.trans h.sp
theorem Base.radical (h : Base A B C S) : rad (B/A)*A=1 := by
  have := h.a
  apply (sq_eq_sq₀ (mul_nonneg (rad_pos _).le h.a.le) (by norm_num)).mp
  rw [mul_pow,rad_sq,div_pow,add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith [h.ab]

theorem Base.hit (h : Base A B C S) {v : Space} {t : ℝ} (g : Blue (B/A) C S v t)
    (pos : 0 < t) : B*t ≤ C*v 0-S*|v 2|+A := by
  have z := mul_le_mul_of_nonneg_right (g.2.2 pos) h.a.le
  rw [mul_right_comm (rad _) _ A,h.radical,sub_mul,mul_right_comm,div_mul_cancel₀ _ h.a.ne'] at z
  linarith
end
end G
