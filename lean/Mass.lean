import Core
import Small
namespace G
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℝ} {z : ι → Space} {w : ι → ℝ}

def Cost (k m : ℝ) (n : ℕ) := 2*(1-k)*m + n*((3*k-1)*m-k)

theorem mass (hk : 1/3 ≤ k) (hk' : k < 1) (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (he : ∑ i, w i • z i = 0)
    (A : Finset ι) (same : ∀ i ∈ A, ∀ j ∈ A, 2*k-1 < inner ℝ (z i) (z j))
    (other : ∀ i ∈ A, ∀ j ∉ A, -k ≤ inner ℝ (z i) (z j))
    (n : ℕ) (hn : A.card ≤ n) (hp : 0 < n) :
    Cost k (∑ j ∈ A, w j) n ≤ 0 ∧ (2 ≤ n → Cost k (∑ j ∈ A, w j) n < 0) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [Cost]
    constructor <;> intros <;> nlinarith
  obtain ⟨i,hi,hmax⟩ := A.exists_max_image w hA
  let f := fun j => w j * ((if j = i then 2*(1-k) else 0) +
    (if j ∈ A then 3*k-1 else 0) - k)
  let g := fun j => inner ℝ (z i) (w j • z j)
  have hfg : ∀ j ∈ univ, f j ≤ g j := by
    intro j _
    unfold f g
    rw [real_inner_smul_right]
    apply mul_le_mul_of_nonneg_left _ (hw j).le
    by_cases e : j = i
    · subst j
      simp [hi,hz]
      linarith
    by_cases hj : j ∈ A
    · simp [e,hj]
      linarith [same i hi j hj]
    simpa [e,hj] using other i hi j hj
  have hg : ∑ j, g j = 0 := by unfold g; rw [← inner_sum,he,inner_zero_right]
  have hf : ∑ j, f j = 2*(1-k)*w i + ((3*k-1)*(∑ j ∈ A, w j)-k) := by
    simp only [f, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq',mem_univ, ite_true, ← sum_mul, hs, ← sum_filter]
    simp
    ring
  have le := sum_le_sum hfg
  rw [hg,hf] at le
  have upper : (∑ j ∈ A, w j) ≤ (n:ℝ)*w i := calc
    _ ≤ ∑ _j ∈ A, w i := sum_le_sum hmax
    _ = A.card * w i := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (hw i).le
  have hh := mul_le_mul_of_nonneg_left upper (show 0 ≤ 2*(1-k) by linarith)
  unfold Cost
  constructor
  · linarith [mul_nonpos_of_nonneg_of_nonpos hn'.le le]
  intro hn2
  by_cases existsJ : ∃ j ∈ A, j ≠ i
  · obtain ⟨j,hj,hnj⟩ := existsJ
    have lt : f j < g j := by
      unfold f g
      rw [real_inner_smul_right]
      apply mul_lt_mul_of_pos_left _ (hw j)
      simp [hnj,hj]
      linarith [same i hi j hj]
    have l := sum_lt_sum hfg ⟨j,mem_univ _,lt⟩
    rw [hg,hf] at l
    linarith [mul_neg_of_pos_of_neg hn' l]
  have ha : A = {i} := by
    ext j
    simp only [mem_singleton]
    exact ⟨fun hj => by_contra fun hn => existsJ ⟨j,hj,hn⟩,fun h => h.symm ▸ hi⟩
  have hu : (∑ j ∈ A, w j) < (n:ℝ)*w i := by
    rw [ha,sum_singleton]
    have : (2:ℝ) ≤ n := by exact_mod_cast hn2
    nlinarith [hw i]
  linarith [mul_lt_mul_of_pos_left hu (show 0 < 2*(1-k) by linarith),
    mul_nonpos_of_nonneg_of_nonpos hn'.le le]
end
end G
