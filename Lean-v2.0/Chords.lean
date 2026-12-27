import Zoom
namespace G
noncomputable section
open Set
variable {x y z p q r s t : ℝ}
set_option maxHeartbeats 800000
theorem blend (hx : x ≤ z) (hy : y ≤ z) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p+q=1) : p*x+q*y ≤ z := by
  linarith [mul_le_mul_of_nonneg_left hx hp,mul_le_mul_of_nonneg_left hy hq,
    congrArg (· * z) he]
theorem blendLt (hx : x < z) (hy : y < z) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p+q=1) : p*x+q*y < z :=
  (blend (le_max_left _ _) (le_max_right _ _) hp hq he).trans_lt (max_lt hx hy)
theorem combi (h : x ≤ z) (k : z ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (1-t)*x+t*y := by
  rcases (h.trans k).eq_or_lt with u|u
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  have l := sub_pos.mpr u
  exact ⟨(z-x)/(y-x),div_nonneg (sub_nonneg.mpr h) l.le,(div_le_iff₀ l).mpr (by linarith),
    by field_simp; ring⟩

theorem chordTest {u v C S : ℝ} (lo : x ≤ C) (hi : C ≤ y)
    (hs : 0 ≤ S) (hu : x^2+u^2 ≤ 1) (hv : y^2+v^2 ≤ 1)
    (he : C^2+S^2=1) (hz : 0 ≤ z)
    (l : x*r-u*z+s < t) (h : y*r-v*z+s < t) : C*r-S*z+s < t := by
  obtain ⟨a,b,c,d⟩ := combi lo hi
  have e := Elem.chord _ _ _ _ _ hu hv b c
  rw [← d] at e
  have f : (1-a)*u+a*v ≤ S := by nlinarith
  have g := blendLt l h (sub_nonneg.mpr c) b (by ring)
  rw [d]; linarith [mul_le_mul_of_nonneg_right f hz]

theorem cutSeg {X Y W Z : Space} (w : W ∈ segment ℝ X Y) (h : Z ∈ segment ℝ X Y) :
    Z ∈ segment ℝ X W ∨ Z ∈ segment ℝ W Y := by
  rw [← insert_endpoints_openSegment] at h
  rcases h with rfl | rfl | h
  · exact .inl (left_mem_segment ..)
  · exact .inr (right_mem_segment ..)
  rw [segment_eq_image_lineMap] at w
  obtain ⟨v,_,rfl⟩ := w
  rcases openSegment_subset_union X Y ⟨v,rfl⟩ h with rfl | a | b
  · exact .inl (right_mem_segment ..)
  · exact .inl (openSegment_subset_segment ℝ _ _ a)
  exact .inr (openSegment_subset_segment ℝ _ _ b)

def CapChord (X Y : Space) (u v : ℝ) :=
  0 ≤ u ∧ 0 ≤ v ∧ ‖X‖^2 ≤ 1+u^2 ∧ ‖Y‖^2 ≤ 1+v^2 ∧ inner ℝ X Y ≤ 1+u*v

theorem capBound {X Y : Space} (h : CapChord X Y x y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (he : p+q=1) :
    tau (p • X+q • Y) ≤ p*x+q*y := by
  obtain ⟨a,b,c,d,e⟩ := h
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
  linarith only [mul_le_mul_of_nonneg_left c (sq_nonneg p),mul_le_mul_of_nonneg_left d (sq_nonneg q),
    mul_le_mul_of_nonneg_left e (mul_nonneg hp hq),congrArg (· ^ 2) he]

theorem normCut {X Y Z : Space} (h : Z ∈ segment ℝ X Y)
    (a : x^2*‖X‖^2 ≤ 1) (b : x^2*‖Y‖^2 ≤ 1) : x^2*‖Z‖^2 ≤ 1 := by
  obtain ⟨p,q,hp,hq,e,rfl⟩ := h
  have k (U : Space) (d : x^2*‖U‖^2 ≤ 1) : |x| *‖U‖ ≤ 1 :=
    (sq_le_sq₀ (by positivity) (by norm_num)).mp (by rw [mul_pow,sq_abs,one_pow]; exact d)
  have v := mul_le_mul_of_nonneg_left (norm_add_le (p • X) (q • Y)) (abs_nonneg x)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg hq] at v
  have j : |x| *‖p • X+q • Y‖ ≤ 1 := by linarith [blend (k X a) (k Y b) hp hq e]
  simpa [mul_pow,sq_abs] using pow_le_pow_left₀ (by positivity) j 2

theorem thirdCut {X Y Z R U V : Space} (h : Z ∈ segment ℝ X Y) (g : R ∈ segment ℝ U V)
    (a : CapChord X Y x y) (b : CapChord U V r s)
    (xu : inner ℝ X U+x*r < 1) (xv : inner ℝ X V+x*s < 1)
    (yu : inner ℝ Y U+y*r < 1) (yv : inner ℝ Y V+y*s < 1) :
    inner ℝ Z R + tau Z*tau R < 1 := by
  obtain ⟨i,j,hi,hj,he,rfl⟩ := h
  obtain ⟨k,l,hk,hl,hf,rfl⟩ := g
  have u := blendLt (blendLt xu xv hk hl hf) (blendLt yu yv hk hl hf) hi hj he
  have v := mul_le_mul (capBound a hi hj he) (capBound b hk hl hf) (tau0 _)
    ((tau0 _).trans (capBound a hi hj he))
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  linarith only [u,v]

def PairFail (A B C S : ℝ) (X : Space) := C*X 0-S*|X 2|+A*tau X < B
theorem pairCut {X Y Z : Space} {A B C S a b e : ℝ}
    (h : Z ∈ segment ℝ X Y) (c : CapChord X Y x y)
    (a0 : 0 ≤ A) (ha : A ≤ a) (hb : b ≤ B) (hs : 0 ≤ S)
    (sg : e = 1 ∨ e = -1)
    (l : C*X 0 - S*(e*X 2) + a*x < b) (r' : C*Y 0 - S*(e*Y 2) + a*y < b) :
    PairFail A B C S Z := by
  have d : e*Z 2 ≤ |Z 2| := by
    rcases sg with rfl|rfl
    · simpa using le_abs_self (Z 2)
    simpa using neg_le_abs (Z 2)
  obtain ⟨i,j,hi,hj,he,rfl⟩ := h
  have v := mul_le_mul ha (capBound c hi hj he) (tau0 _) (a0.trans ha)
  have w := mul_le_mul_of_nonneg_left d hs
  unfold PairFail
  simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at w ⊢
  linarith only [v,w,blendLt l r' hi hj he,hb]
end
end G


