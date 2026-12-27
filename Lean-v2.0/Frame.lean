import Reduce
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
noncomputable section
namespace G
open Submodule
open scoped InnerProductSpace
abbrev Motion := Space ≃ₗᵢ[ℝ] Space
set_option maxHeartbeats 1200000 in
theorem rotate {u v a b : Space} (hu : ‖u‖ = ‖a‖) (hv : ‖v‖ = ‖b‖)
    (h : inner ℝ u v = inner ℝ a b) : ∃ f : Motion, f u = a ∧ f v = b := by
  let f : Motion := reflection (ℝ ∙ (u-a))ᗮ
  have e : f u = a := reflection_sub hu
  let g : Motion := reflection (ℝ ∙ (f v-b))ᗮ
  have i : inner ℝ a (f v) = inner ℝ a b := by
    rw [← h, ← e,f.inner_map_map]
  have j : a ∈ (ℝ ∙ (f v-b))ᗮ := by
    rw [mem_orthogonal_singleton_iff_inner_right,real_inner_comm,inner_sub_right,i,sub_self]
  exact ⟨f.trans g, by change g (f u) = a; rw [e]; exact reflection_mem_subspace_eq_self j,
    by change g (f v) = b; exact reflection_sub ((f.norm_map v).trans hv)⟩

structure Params (m C S : ℝ) : Prop where
  pos : 0 < m
  small : 1 < 8*m^2
  c : 0 ≤ C
  s : 0 ≤ S
  unit : C^2+S^2=1
  bound : C^2 ≤ threshold m

theorem frame {u v : Space} {m : ℝ} (hm : 0 < m) (hs : 1 < 8*m^2)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (h : Close m u v) :
    ∃ C S, Params m C S ∧ ∃ f : Motion, f u = vec C 0 S ∧ f v = vec C 0 (-S) := by
  let C := ‖u+v‖/2
  let S := ‖u-v‖/2
  have hc : C^2 = (1+inner ℝ u v)/2 := by
    unfold C
    rw [div_pow,norm_add_sq_real,hu,hv]; ring
  have ht : S^2 = (1-inner ℝ u v)/2 := by
    unfold S
    rw [div_pow,norm_sub_sq_real,hu,hv]; ring
  have U : C^2+S^2=1 := by linarith
  refine ⟨C,S,⟨hm,hs,by unfold C; positivity,by unfold S; positivity,U,by unfold Close at h; linarith⟩,?_⟩
  apply rotate
  · rw [hu,← sq_eq_sq₀ (by norm_num) (norm_nonneg _),norm3]; simp [vec,U]
  · rw [hv,← sq_eq_sq₀ (by norm_num) (norm_nonneg _),norm3]; simp [vec,U]
  rw [inner3 (vec _ _ _)]
  simp [vec]
  nlinarith
end G

