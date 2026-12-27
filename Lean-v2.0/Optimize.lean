import Sphere
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Dual
noncomputable section
namespace G
open Finset Set Filter Topology
def Good (F : Finset Disk) (o : Space) (k : ℝ) :=
  0 < o 2 ∧ (∀ d ∈ F, cot d o ≤ k) ∧ ∀ x : Space, 0 < x 2 → ∃ d ∈ F, k ≤ cot d x
def region (F : Finset Disk) (k : ℝ) :=
  {o : Space | 0 ≤ o 2 ∧ ∀ d ∈ F, H d o ≤ k * (2*d.r*o 2)}

variable {F : Finset Disk}
theorem compact (hne : F.Nonempty) (k : ℝ) : IsCompact (region F k) := by
  obtain ⟨d,hd⟩ := hne
  apply (isCompact_closedBall (vec d.x d.y (k*d.r)) (Real.sqrt (d.r^2+(k*d.r)^2))).of_isClosed_subset
  · unfold region
    simp only [ofPred_and, ofPred_forall]
    apply IsClosed.inter (isClosed_le continuous_const (by fun_prop))
    apply isClosed_iInter
    intro e
    apply isClosed_iInter
    intro _
    unfold H
    apply isClosed_le <;> fun_prop
  intro o ho
  have h := ho.2 d hd
  rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity),norm3]
  simp [vec]
  unfold H at h
  linarith

theorem optimum (hne : F.Nonempty) (hf : ∀ d ∈ F, 0 < d.r)
    (hc : ¬ ∃ p : Plane, ∀ d ∈ F, p ∈ d.body) : ∃ o k, Good F o k := by
  let M := fun o => F.sup' hne (fun d => cot d o)
  let z := vec 0 0 1
  let k := M z
  have sub (o : Space) (ho : 0 < o 2) (h : M o ≤ k) : o ∈ region F k := by
    refine ⟨ho.le,fun d hd => ?_⟩
    have hd' := hf d hd
    exact (div_le_iff₀ (by positivity : 0 < 2*d.r*o 2)).mp
      ((le_sup' (fun d => cot d o) hd).trans h)
  have pos (o : Space) (h : o ∈ region F k) : 0 < o 2 := by
    refine h.1.lt_of_ne fun he => hc ⟨pt (o 0) (o 1), fun d hd => ?_⟩
    have hu := h.2 d hd
    rw [mem]
    simp [H,← he] at hu
    simp [pt]
    linarith
  have cont : ContinuousOn M (region F k) := by
    apply ContinuousOn.finset_sup'_apply (f := cot) hne
    intro d hd
    have hu : Continuous (H d) := by unfold H; fun_prop
    have hv : Continuous (fun o : Space => 2*d.r*o 2) := by fun_prop
    exact hu.continuousOn.div hv.continuousOn (fun o ho =>
      (mul_pos (mul_pos (by norm_num) (hf d hd)) (pos o ho)).ne')
  obtain ⟨o,ho,h⟩ := (compact hne k).exists_isMinOn ⟨z,sub z (by simp [z,vec]) le_rfl⟩ cont
  refine ⟨o, M o, pos o ho, fun d hd => le_sup' (fun d => cot d o) hd, fun x hx => ?_⟩
  obtain ⟨e,he,heq⟩ := exists_mem_eq_sup' hne (fun d => cot d x)
  refine ⟨e,he,?_⟩
  rw [← heq]
  by_cases hh : M x ≤ k
  · exact h (sub x hx hh)
  exact (h (sub z (by simp [z,vec]) le_rfl)).trans (le_of_not_ge hh)
end G

