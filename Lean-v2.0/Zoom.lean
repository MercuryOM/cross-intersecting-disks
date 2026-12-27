import Polar
import Elementary
noncomputable section
namespace G
open Finset
def tau (X : Space) := Real.sqrt (‖X‖^2-1)
theorem tau0 (X) : 0 ≤ tau X := Real.sqrt_nonneg _
theorem tauSq {X} (h : 1 ≤ ‖X‖^2) : tau X ^ 2 = ‖X‖^2-1 :=
  Real.sq_sqrt (sub_nonneg.mpr h)
theorem faceTau {p X : Space} (hp : ‖p‖=1) (h : inner ℝ X p = 1) : tau X = ‖X-p‖ := by
  unfold tau
  rw [show ‖X‖^2-1=‖X-p‖^2 by rw [norm_sub_sq_real,hp,h]; ring,Real.sqrt_sq (norm_nonneg _)]

set_option maxHeartbeats 1200000
theorem stretch {p w R : Space} {l b T : ℝ}
    (hp : ‖p‖=1) (hw : inner ℝ w p = 0) (hl : 1 ≤ l)
    (hr : ‖R‖^2=b^2+T^2) (hb : 0 ≤ b) (ht : 0 ≤ T)
    (h : b ≤ inner ℝ (p+w) R + tau (p+w)*T) :
    b ≤ inner ℝ (p+l • w) R + tau (p+l • w)*T := by
  have pp : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq,hp]; norm_num
  have ll : 0 ≤ l := by linarith
  rw [faceTau hp (by rw [inner_add_left,pp,hw,add_zero]),add_sub_cancel_left,inner_add_left] at h
  rw [faceTau hp (by rw [inner_add_left,pp,real_inner_smul_left,hw]; ring),add_sub_cancel_left,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg ll,inner_add_left,real_inner_smul_left]
  rcases le_or_gt (inner ℝ p R) b with u | u
  · linarith only [h,mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ inner ℝ w R + ‖w‖*T by linarith)]
  let s := inner ℝ p R
  have k : ‖R-s • p‖ ≤ T := by
    apply (sq_le_sq₀ (norm_nonneg _) ht).mp
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,hp,mul_one,sq_abs,
      real_inner_comm p R,hr]
    unfold s; nlinarith
  have j := norm_inner_le_norm w (R-s • p) (𝕜 := ℝ)
  rw [Real.norm_eq_abs,inner_sub_right,real_inner_smul_right,hw,mul_zero,sub_zero] at j
  have g : 0 ≤ inner ℝ w R + ‖w‖*T :=
    by linarith [(neg_le_abs _).trans j,mul_le_mul_of_nonneg_left k (norm_nonneg w)]
  linarith [mul_nonneg ll g]

def Raised (V : Quad) (B : ℝ) (X : Space) := Edge V X ∧ 1 < B^2*‖X‖^2

theorem Polar.zoom {P V : Quad} (h : Polar P V) {v : Space} {t A B : ℝ}
    (ha : 0 < A) (hb : 0 < B) (unit : A^2+B^2=1)
    (hv : ‖v‖^2 = 1+t^2) (ht : t*A ≤ B) (miss : ¬Hits (sites P) v t) :
    0 < t ∧ ∃ X, Raised V B X ∧
      ∀ R : Space, ∀ b T : ℝ, ‖R‖^2=b^2+T^2 → 0 ≤ b → 0 ≤ T →
        b*t ≤ inner ℝ v R + T → b ≤ inner ℝ X R + tau X*T := by
  have nv : v ≠ 0 := by rintro rfl; simp at hv; nlinarith
  have m (i) : inner ℝ v (P i) < t := lt_of_not_ge fun g =>
    miss ⟨_,mem_image_of_mem P (mem_univ i),g⟩
  obtain ⟨i,hi⟩ := h.positive nv
  have pos := hi.trans (m i)
  let D := t⁻¹ • v
  have md (i) : inner ℝ D (P i) < 1 := by
    rw [show D = t⁻¹ • v from rfl,real_inner_smul_left,inv_mul_lt_iff₀ pos, mul_one]
    exact m i
  obtain ⟨a,al,inside,j,_,ej⟩ := h.ray 0 D (smul_ne_zero (by positivity) nv)
    (by rw [zero_add]; exact fun k => (md k).le)
  rw [zero_add] at inside ej
  let p := P j
  let Y := a • D
  have aa : 1 < a := al.lt_of_ne fun e => by
    rw [← e,one_smul] at ej; exact (md j).ne ej
  have ap : 0 < a := by linarith
  have yd : ‖Y‖^2 = a^2*(t⁻¹)^2*(1+t^2) := by
    unfold Y D
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
        sq_abs,sq_abs,hv,mul_assoc]
  have y1 : ‖Y‖^2 = a^2*(1+(t⁻¹)^2) := by rw [yd]; field_simp; ring
  have y2 : 1+(t⁻¹)^2 < ‖Y‖^2 := by
    rw [y1]; nlinarith [mul_pos (show 0 < a^2-1 by nlinarith) (show 0 < 1+(t⁻¹)^2 by positivity)]
  have by2 : 1 < B^2*‖Y‖^2 := by
    have u : A ≤ B*t⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ pos,mul_comm]; exact ht
    have d := pow_le_pow_left₀ ha.le u 2
    rw [mul_pow] at d
    linarith [mul_lt_mul_of_pos_left y2 (sq_pos_of_pos hb)]
  let w := Y-p
  have up : ‖p‖=1 := h.unit _
  have wp : inner ℝ w p = 0 := by
    unfold w; rw [inner_sub_left,real_inner_self_eq_norm_sq,up,show inner ℝ Y p = 1 from ej]; norm_num
  have pw : p+w=Y := add_sub_cancel _ _
  have nw : w ≠ 0 := by
    intro e
    rw [e,add_zero] at pw
    rw [← pw,up] at y2; nlinarith
  obtain ⟨l,ll,hx,k,dk,ek⟩ := h.ray p w nw (pw.symm ▸ inside : Inside P (p+w))
  have jk : j ≠ k := by rintro rfl; exact dk.ne wp.symm
  have ep : inner ℝ (p+l • w) p = 1 := by
    rw [inner_add_left,real_inner_smul_left,wp,real_inner_self_eq_norm_sq,up]; ring
  refine ⟨pos,_,⟨h.edge hx jk ep ek,by2.trans_le ?_⟩,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← pw,norm_add_sq_real,norm_add_sq_real,real_inner_smul_right,real_inner_comm w p,
      wp,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    nlinarith [mul_nonneg (show 0 ≤ l^2-1 by nlinarith) (sq_nonneg ‖w‖)]
  intro R b T hr b0 t0 g
  apply stretch up wp ll hr b0 t0
  rw [pw]
  have q := Elem.radial a t⁻¹ (tau Y) al (tau0 _) (by rw [tauSq (by nlinarith),y1])
  have z : b ≤ t⁻¹*(inner ℝ v R+T) := by rw [le_inv_mul_iff₀ pos,mul_comm]; exact g
  rw [show Y = a • (t⁻¹ • v) from rfl,real_inner_smul_left,real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left z ap.le,mul_le_mul_of_nonneg_right q t0,
    mul_le_mul_of_nonneg_right al b0]
#print axioms Polar.zoom
end G
