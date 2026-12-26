import Face
namespace G
noncomputable section
open Finset
open scoped Classical

def score (P v X : Space) := inner ℝ X v + ‖X-P‖
def Transfer (m C S : ℝ) :=
  ∀ b u w, 0 ≤ u → u ≤ 1 → 0 ≤ w → w ≤ 1 → 1+m^2 < m^2*‖face b u w‖^2 →
    Layout m C S (fun v s => s ≤ score (anchor b) v (face b u w))

theorem transferSwitch {m C S : ℝ} (h : Transfer m C S) : Switch m C S := by
  refine ⟨trial,trial_ok,?_⟩
  intro x t hx ht miss
  obtain ⟨hr,hr'⟩ := miss_trial hx miss
  obtain ⟨b,u,w,u0,u1,w0,w1,he⟩ := parametrize hr
  have eq : (rho x)^2 * ‖face b u w‖^2 = 1+t^2 := by
    rw [← he,norm_smul,flip_norm,Real.norm_eq_abs,abs_of_pos (by positivity),mul_pow,hx]
    field_simp
  have t0 := hr.trans hr'
  have diff : (rho x)^2 < t^2 := by gcongr
  have lo : 1+m^2 < m^2*‖face b u w‖^2 := by
    have d : 1 < ‖face b u w‖^2 := by
      by_contra! z
      nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg (rho x))]
    have es : t^2 ≤ m^2 := by gcongr
    nlinarith [mul_lt_mul_of_pos_right diff (show 0 < ‖face b u w‖^2 by linarith),
      mul_nonneg (sub_nonneg.mpr es) (sub_nonneg.mpr d.le)]
  obtain ⟨P,hp,cover⟩ := h b u w u0 u1 w0 w1 lo
  refine ⟨t0,P.image (flip x),⟨card_image_le.trans hp.1,?_⟩,?_⟩
  · intro p hpp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hpp
    rw [flip_norm,hp.2 _ hq]
  intro v s hv hit
  have hf : Blue m C S (flip x v) s := by
    refine ⟨by rw [flip_norm,hv.1],hv.2.1,?_⟩
    simp [flip,vec]
    split_ifs <;> simpa using hv.2.2
  have g : 0 < s → s ≤ score (anchor b) (flip x v) (face b u w) := by
    intro hs
    have hq : 1 ≤ rho x * ‖face b u w - anchor b‖ := by
      apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
      rw [mul_pow,anchor_dist]
      linarith
    unfold score
    rw [← he,real_inner_smul_left,flip_both,he]
    apply le_of_mul_le_mul_left _ hr
    rw [mul_add, mul_inv_cancel_left₀ hr.ne']
    linarith [hit hs,mul_lt_mul_of_pos_right hr' hs]
  obtain ⟨p,hpp,hpt⟩ := cover _ _ hf g
  exact ⟨_,mem_image_of_mem _ hpp,by rwa [flip_inner]⟩

theorem scalar {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = (1-t)*l+t*r := by
  obtain ⟨t,a,b,he⟩ := fraction (sub_nonneg.mpr hl) (sub_le_sub_right hr l)
  exact ⟨t,a,b,by linarith⟩

def Ends (l r x : ℝ) := x = l ∨ x = r
def Corner (f : Space → ℝ) :=
  ∀ a b : Space, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    f ((1-t) • a + t • b) ≤ (1-t)*f a + t*f b

theorem normCorner : Corner (fun x => ‖x‖) := by
  intro a b t ht hu
  exact (norm_add_le _ _).trans (by
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ht,
      abs_of_nonneg (sub_nonneg.mpr hu)])
theorem scoreCorner (P v : Space) : Corner (score P v) := by
  intro a b t ht hu
  have e : (1-t) • a + t • b - P = (1-t) • (a-P)+t • (b-P) := by module
  simp only [score,inner_add_left,real_inner_smul_left,e]
  linarith [normCorner (a-P) (b-P) t ht hu]

theorem maxEnd {f : Space → ℝ} (hf : Corner f) (g : ℝ → Space)
    (hg : ∀ t l r : ℝ, g ((1-t)*l+t*r) = (1-t) • g l+t • g r)
    {l r x : ℝ} (hl : l ≤ x) (hr : x ≤ r) :
    ∃ y, Ends l r y ∧ f (g x) ≤ f (g y) := by
  obtain ⟨t,a,b,rfl⟩ := scalar hl hr
  rw [hg]
  have bound := hf (g l) (g r) t a b
  rcases le_total (f (g l)) (f (g r)) with h | h
  · exact ⟨r,.inr rfl,by nlinarith⟩
  exact ⟨l,.inl rfl,by nlinarith⟩

theorem corners {f : Space → ℝ} (hf : Corner f) (b : Bool) {l r j k u w : ℝ}
    (hl : l ≤ u) (hr : u ≤ r) (hj : j ≤ w) (hk : w ≤ k) :
    ∃ i z, Ends l r i ∧ Ends j k z ∧ f (face b u w) ≤ f (face b i z) := by
  obtain ⟨i,hi,ei⟩ := maxEnd hf (fun u => face b u w)
    (by intro t l r; ext n; fin_cases n <;> cases b <;> simp [face,vec] <;> ring) hl hr
  obtain ⟨z,hz,ez⟩ := maxEnd hf (face b i)
    (by intro t l r; ext n; fin_cases n <;> cases b <;> simp [face,vec] <;> ring) hj hk
  exact ⟨i,z,hi,hz,ei.trans ez⟩
#print axioms transferSwitch
#print axioms corners
end
end G

