import Sphere
noncomputable section
namespace G
def Y (d : Disk) (o : Space) := (2*d.r*o 2)⁻¹ • L d o
def rad (s : ℝ) := Real.sqrt (1+s^2)
theorem rad_pos (s : ℝ) : 0 < rad s := by unfold rad; positivity
theorem rad_sq (s : ℝ) : rad s ^ 2 = 1+s^2 := Real.sq_sqrt (by positivity)
variable {d e : Disk} {o : Space}
theorem Ysq (hd : 0 < d.r) (ho : 0 < o 2) : ‖Y d o‖^2 = 1 + cot d o ^2 := by
  rw [Y,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Lsq,cot]
  field_simp
  ring
theorem Yeq (hd : 0 < d.r) (ho : 0 < o 2) : Y d o = rad (cot d o) • axisV d o := by
  have hr : rad (cot d o) = ‖Y d o‖ :=
    (sq_eq_sq₀ (rad_pos _).le (norm_nonneg _)).mp ((rad_sq _).trans (Ysq hd ho).symm)
  rw [hr,Y,axisV,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),smul_smul,mul_assoc _ ‖L d o‖,
    mul_inv_cancel₀ (Lpos hd ho).ne',mul_one]
theorem scaled (hd : 0 < d.r) (ho : 0 < o 2) (p : Space) :
    p ∈ imageD d o ↔ ‖p‖ = 1 ∧ cot d o ≤ inner ℝ (Y d o) p := by
  rw [in_image hd ho,cot,Y,real_inner_smul_left,div_eq_inv_mul,
    mul_le_mul_iff_right₀ (by positivity : 0 < (2*d.r*o 2)⁻¹)]

theorem contact {v w p : Space} {s t : ℝ} (hv : ‖v‖^2 = 1+s^2) (hw : ‖w‖^2 = 1+t^2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : ‖p‖ = 1)
    (h : s ≤ inner ℝ v p) (g : t ≤ inner ℝ w p) : s*t-1 ≤ inner ℝ v w := by
  have hq := sq_nonneg ‖v+w-(s+t) • p‖
  rw [norm_sub_sq_real,norm_add_sq_real,inner_add_left,real_inner_smul_right,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,hp,mul_one,sq_abs,hv,hw] at hq
  linarith [mul_le_mul_of_nonneg_left (add_le_add h g) (add_nonneg hs ht)]

theorem disks_contact (hd : 0 < d.r) (he : 0 < e.r) (ho : 0 < o 2)
    (hs : 0 ≤ cot d o) (ht : 0 ≤ cot e o) (meet : (d.body ∩ e.body).Nonempty) :
    cot d o*cot e o-1 ≤ inner ℝ (Y d o) (Y e o) := by
  obtain ⟨p,h,g⟩ := meet
  obtain ⟨hp,h1⟩ := (scaled hd ho _).mp (forward hd ho h)
  exact contact (Ysq hd ho) (Ysq he ho) hs ht hp h1
    ((scaled he ho _).mp (forward he ho g)).2
end G

