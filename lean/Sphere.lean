import Core
noncomputable section
namespace G
open Finset
def H (d : Disk) (o : Space) :=
  (d.x-o 0)^2+(d.y-o 1)^2 + o 2^2 - d.r^2
def L (d : Disk) (o : Space) :=
  vec (2*o 2*(d.x-o 0)) (2*o 2*(d.y-o 1)) (H d o - 2*o 2^2)
def cot (d : Disk) (o : Space) := H d o / (2*d.r*o 2)
def axisV (d : Disk) (o : Space) := ‖L d o‖⁻¹ • L d o
def level (d : Disk) (o : Space) := H d o / ‖L d o‖
def Cap (v : Space) (t : ℝ) := {p : Space | ‖p‖ = 1 ∧ t ≤ inner ℝ v p}
def imageD (d : Disk) (o : Space) := Cap (axisV d o) (level d o)

theorem Lsq (d : Disk) (o : Space) :
    ‖L d o‖^2 = (H d o)^2 + (2*d.r*o 2)^2 := by
  rw [norm3]
  simp [L, H, vec]
  ring

variable {d : Disk} {o : Space}
theorem Lpos (hd : 0 < d.r) (ho : 0 < o 2) : 0 < ‖L d o‖ := by
  nlinarith [Lsq d o,norm_nonneg (L d o),sq_pos_of_pos (show 0 < 2*d.r*o 2 by positivity),
    sq_nonneg (H d o)]
theorem unitV (hd : 0 < d.r) (ho : 0 < o 2) : ‖axisV d o‖ = 1 := by
  simp [axisV,norm_smul,(Lpos hd ho).ne']
theorem in_image (hd : 0 < d.r) (ho : 0 < o 2) (p : Space) :
    p ∈ imageD d o ↔ ‖p‖ = 1 ∧ H d o ≤ inner ℝ (L d o) p := by
  simp only [imageD, Cap, Set.mem_ofPred_eq, level, axisV, real_inner_smul_left]
  rw [div_eq_inv_mul, mul_le_mul_iff_right₀ (inv_pos.mpr (Lpos hd ho))]

def stereo (o : Space) (p : Plane) :=
  let a := p 0-o 0
  let b := p 1-o 1
  let k := a^2+b^2+o 2^2
  vec (2*o 2*a/k) (2*o 2*b/k) ((a^2+b^2-o 2^2)/k)
def back (o n : Space) := pt (o 0+o 2*n 0/(1-n 2)) (o 1+o 2*n 1/(1-n 2))

set_option maxHeartbeats 1500000
theorem forward (hd : 0 < d.r) (ho : 0 < o 2) {p : Plane} (h : p ∈ d.body) :
    stereo o p ∈ imageD d o := by
  rw [in_image hd ho]
  rw [mem] at h
  have hk : 0 < (p 0-o 0)^2+(p 1-o 1)^2+o 2^2 := by positivity
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp
    rw [norm3]
    simp [stereo,vec]
    field_simp
    ring
  rw [inner3]
  simp [L,vec,stereo,H]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (o 2))]

theorem backward (hd : 0 < d.r) (ho : 0 < o 2) {n : Space} (h : n ∈ imageD d o) :
    back o n ∈ d.body := by
  rw [in_image hd ho, inner3] at h
  obtain ⟨hn,hs⟩ := h
  simp [L,vec] at hs
  have he := norm3 n
  rw [hn] at he
  have hz : 0 < 1-n 2 := by
    by_contra! hc
    have z : n 2 = 1 := by nlinarith [sq_nonneg (n 0),sq_nonneg (n 1)]
    have a : n 0 = 0 := by nlinarith [sq_nonneg (n 1)]
    have b : n 1 = 0 := by nlinarith
    simp [a,b,z] at hs
    nlinarith
  rw [mem]
  simp [back,pt]
  field_simp
  unfold H at hs
  linarith only [mul_le_mul_of_nonneg_right hs hz.le,
    congrArg (fun x : ℝ => o 2^2*x) he]

theorem pull {F : Finset Disk} (ho : 0 < o 2) (hf : ∀ d ∈ F, 0 < d.r)
    (P : Finset Space) (hc : P.card ≤ 4) (cover : ∀ d ∈ F, ∃ p ∈ P, p ∈ imageD d o) :
    Pierce 4 F := by
  classical
  refine ⟨P.image (back o), card_image_le.trans hc, ?_⟩
  intro d hd
  obtain ⟨p,hp,hh⟩ := cover d hd
  exact ⟨_,mem_image_of_mem _ hp,backward (hf d hd) ho hh⟩
end G
