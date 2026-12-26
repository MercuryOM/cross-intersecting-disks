import Scaled
noncomputable section
namespace G
open Finset
theorem signs {x y z t : ℝ} (h : 3*t^2 ≤ x^2+y^2+z^2) :
    t ≤ x+y+z ∨ t ≤ x-y-z ∨ t ≤ -x+y-z ∨ t ≤ -x-y+z := by
  by_contra! hh
  obtain ⟨a,b,c,d⟩ := hh
  linarith only [h, mul_pos (sub_pos.mpr a) (sub_pos.mpr b),
    mul_pos (sub_pos.mpr a) (sub_pos.mpr c),mul_pos (sub_pos.mpr a) (sub_pos.mpr d),
    mul_pos (sub_pos.mpr b) (sub_pos.mpr c),mul_pos (sub_pos.mpr b) (sub_pos.mpr d),
    mul_pos (sub_pos.mpr c) (sub_pos.mpr d)]

def T (x y z : ℝ) := (Real.sqrt 3)⁻¹ • vec x y z
theorem tet {F : Finset Disk} {o : Space} {m : ℝ} (hf : ∀ d ∈ F, 0 < d.r)
    (ho : 0 < o 2) (hm : ∀ d ∈ F, cot d o ≤ m) (h : ¬ (0 < m ∧ 1 < 8*m^2)) :
    Pierce 4 F := by
  classical
  apply pull ho hf {T 1 1 1,T 1 (-1) (-1),T (-1) 1 (-1),T (-1) (-1) 1}
    (by exact card_le_four)
  intro d hd
  have sq := Ysq (hf d hd) ho
  rw [norm3] at sq
  have aux (x y z : ℝ) (u : x^2+y^2+z^2=3)
      (v : Real.sqrt 3 * cot d o ≤ x*Y d o 0+y*Y d o 1+z*Y d o 2) :
      T x y z ∈ imageD d o := by
    rw [scaled (hf d hd) ho,T,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      real_inner_smul_right,le_inv_mul_iff₀ (by positivity)]
    constructor
    · rw [inv_mul_eq_one₀ (by positivity)]
      symm
      apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [norm3, Real.sq_sqrt (by norm_num)]
      simpa [vec] using u
    rw [inner3]
    simp [vec]
    linarith
  have hv : Real.sqrt 3 * cot d o ≤ Y d o 0+Y d o 1+Y d o 2 ∨
      Real.sqrt 3 * cot d o ≤ Y d o 0-Y d o 1-Y d o 2 ∨
      Real.sqrt 3 * cot d o ≤ -Y d o 0+Y d o 1-Y d o 2 ∨
      Real.sqrt 3 * cot d o ≤ -Y d o 0-Y d o 1+Y d o 2 := by
    by_cases he : cot d o ≤ 0
    · have hn := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) he
      by_contra! hb
      rcases hb with ⟨a,b,c,e⟩
      linarith
    apply signs
    rw [mul_pow,Real.sq_sqrt (by norm_num),sq]
    have hu := not_lt.mp (fun e => h ⟨(not_le.mp he).trans_le (hm d hd),e⟩)
    nlinarith [hm d hd]
  rcases hv with a | a | a | a
  · exact ⟨_,by simp,aux 1 1 1 (by norm_num) (by linarith)⟩
  · exact ⟨_,by simp,aux 1 (-1) (-1) (by norm_num) (by linarith)⟩
  · exact ⟨_,by simp,aux (-1) 1 (-1) (by norm_num) (by linarith)⟩
  · exact ⟨_,by simp,aux (-1) (-1) 1 (by norm_num) (by linarith)⟩
end G

