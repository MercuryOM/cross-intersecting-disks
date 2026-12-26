import Layout
namespace G
noncomputable section
open Finset
open scoped Classical

def trial : Finset Space :=
  {vec (3/5) 0 (4/5), vec (3/5) 0 (-4/5),vec (-3/5) (4/5) 0,vec (-3/5) (-4/5) 0}
theorem trial_ok : ValidSites trial := by
  refine ⟨card_le_four,?_⟩
  intro p hp
  simp only [trial,mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;>
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).mp <;>
    rw [norm3] <;> norm_num [vec]

def flip (x v : Space) :=
  vec (v 0) (if 0 ≤ x 1 then v 1 else -v 1) (if 0 ≤ x 2 then v 2 else -v 2)
theorem flip_inner (x v p : Space) : inner ℝ v (flip x p) = inner ℝ (flip x v) p := by
  rw [inner3,inner3]
  simp [flip,vec]
theorem flip_norm (x v : Space) : ‖flip x v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm3,norm3]
  simp [flip,vec]
theorem flip_both (x v : Space) : inner ℝ (flip x x) (flip x v) = inner ℝ x v := by
  rw [inner3,inner3]
  simp [flip,vec]
  split_ifs <;> ring

def rho (x : Space) := max ((3*x 0+4*|x 2|)/5) ((-3*x 0+4*|x 1|)/5)
theorem miss_trial {x : Space} {t : ℝ} (hx : ‖x‖^2 = 1+t^2) (miss : ¬Hits trial x t) :
    0 < rho x ∧ rho x < t := by
  have a := le_max_left ((3*x 0+4*|x 2|)/5) ((-3*x 0+4*|x 1|)/5)
  have b := le_max_right ((3*x 0+4*|x 2|)/5) ((-3*x 0+4*|x 1|)/5)
  constructor
  · by_contra! hh
    unfold rho at hh
    have u : x 0 = 0 := by linarith [abs_nonneg (x 1),abs_nonneg (x 2)]
    have v : x 1 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 1)])
    have w : x 2 = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (x 2)])
    rw [norm3,u,v,w] at hx
    nlinarith
  simp [Hits,trial,inner3,vec] at miss
  unfold rho
  rcases miss with ⟨u,v,w,q⟩
  apply max_lt
  · cases le_total 0 (x 2) with
    | inl h => rw [abs_of_nonneg h]; linarith
    | inr h => rw [abs_of_nonpos h]; linarith
  · cases le_total 0 (x 1) with
    | inl h => rw [abs_of_nonneg h]; linarith
    | inr h => rw [abs_of_nonpos h]; linarith

def face (b : Bool) (u w : ℝ) :=
  vec (5/3*(2*u-1)) (5/2*u*(if b then w else 1)) (5/2*(1-u)*(if b then 1 else w))
def anchor (b : Bool) :=
  if b then vec (3/5) 0 (4/5) else vec (-3/5) (4/5) 0

theorem anchor_dist (b : Bool) (u w : ℝ) :
    ‖face b u w - anchor b‖^2 = ‖face b u w‖^2 - 1 := by
  rw [norm3,norm3]
  cases b <;> simp [anchor,face,vec] <;> ring

theorem fraction {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a = b*t := by
  by_cases h : b = 0
  · exact ⟨0,le_rfl,by norm_num,by linarith⟩
  have : 0 < b := (ha.trans hb).lt_of_ne (Ne.symm h)
  exact ⟨a/b,by positivity,(div_le_iff₀ this).mpr (by simpa using hb),by field_simp⟩

theorem parametrize {x : Space} (h : 0 < rho x) :
    ∃ b u w, 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ w ∧ w ≤ 1 ∧ (rho x)⁻¹ • flip x x = face b u w := by
  let X := (rho x)⁻¹ • flip x x
  have hx : X 0 = x 0/rho x := by simp [X,flip,vec,div_eq_inv_mul]
  have hy : X 1 = |x 1|/rho x := by simp [X,flip,vec,div_eq_inv_mul]; split <;> rename_i e; rw [abs_of_nonneg e]; rw [abs_of_neg (lt_of_not_ge e),mul_neg]
  have hz : X 2 = |x 2|/rho x := by simp [X,flip,vec,div_eq_inv_mul]; split <;> rename_i e; rw [abs_of_nonneg e]; rw [abs_of_neg (lt_of_not_ge e),mul_neg]
  have hy0 : 0 ≤ X 1 := by rw [hy]; positivity
  have hz0 : 0 ≤ X 2 := by rw [hz]; positivity
  have a : 3*X 0 + 4*X 2 ≤ 5 := by
    rw [hx,hz]; field_simp; linarith [show (3*x 0+4*|x 2|)/5 ≤ rho x from le_max_left _ _]
  have c : -3*X 0 + 4*X 1 ≤ 5 := by
    rw [hx,hy]; field_simp; linarith [show (-3*x 0+4*|x 1|)/5 ≤ rho x from le_max_right _ _]
  let u := (3*X 0+5)/10
  have u0 : 0 ≤ u := by unfold u; linarith
  have u1 : u ≤ 1 := by unfold u; linarith
  rcases max_choice ((3*x 0+4*|x 2|)/5) ((-3*x 0+4*|x 1|)/5) with e | e
  · have eq : 3*X 0 + 4*X 2 = 5 := by
      rw [hx,hz]; field_simp; change rho x = _ at e; linarith
    obtain ⟨w,w0,w1,hw⟩ := fraction hy0 (show X 1 ≤ 5/2*u by unfold u; linarith)
    refine ⟨true,u,w,u0,u1,w0,w1,?_⟩
    change X = _
    ext i; fin_cases i <;> simp [face,vec] <;> unfold u at * <;> linarith
  · have eq : -3*X 0 + 4*X 1 = 5 := by
      rw [hx,hy]; field_simp; change rho x = _ at e; linarith
    obtain ⟨w,w0,w1,hw⟩ := fraction hz0 (show X 2 ≤ 5/2*(1-u) by unfold u; linarith)
    refine ⟨false,u,w,u0,u1,w0,w1,?_⟩
    change X = _
    ext i; fin_cases i <;> simp [face,vec] <;> unfold u at * <;> linarith
end
end G
