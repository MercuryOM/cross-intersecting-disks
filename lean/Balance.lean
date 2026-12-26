import Optimize
noncomputable section
namespace G
open Set Filter Topology
def Active (F : Finset Disk) (o : Space) (k : ℝ) :=
  {d | d ∈ F ∧ cot d o = k}
def directions (F : Finset Disk) (o : Space) (k : ℝ) :=
  (fun d => axisV d o) '' Active F o k

variable {F : Finset Disk} {o : Space} {k : ℝ}
def residual (d : Disk) (x : Space) (r : ℝ) := H d x - r*(2*d.r*x 2)
theorem descent (d : Disk) (v : Space) (hd : 0 < d.r) (ho : 0 < o 2)
    (ha : cot d o = k) (hv : 0 < inner ℝ v (axisV d o)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, residual d (o+t • v) k < 0 := by
  rw [axisV,real_inner_smul_right] at hv
  have hp := pos_of_mul_pos_right hv (by positivity)
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, t * (o 2 * ‖v‖^2) < inner ℝ v (L d o) :=
    (show Continuous (fun t : ℝ => t*(o 2 * ‖v‖^2)) by fun_prop).continuousWithinAt
      (gt_mem_nhds (show (0:ℝ)*(o 2*‖v‖^2) < inner ℝ v (L d o) by rwa [zero_mul]))
  filter_upwards [hl,self_mem_nhdsWithin] with t ht ht'
  have ha' := (div_eq_iff (by positivity : 2*d.r*o 2 ≠ 0)).mp ha
  have he : o 2 * residual d (o+t • v) k =
      t * (t * (o 2 * ‖v‖^2) - inner ℝ v (L d o)) := by
    rw [inner3,norm3]
    simp [residual,L,vec,H]
    unfold H at ha'
    linear_combination (o 2 + t * v 2) * ha'
  apply neg_of_mul_neg_right _ ho.le
  rw [he]
  exact mul_neg_of_pos_of_neg (show 0 < t from ht') (sub_neg.mpr ht)

theorem balance (hf : ∀ d ∈ F, 0 < d.r) (h : Good F o k) :
    (0 : Space) ∈ convexHull ℝ (directions F o k) := by
  have hfin : (directions F o k).Finite :=
    ((F.finite_toSet.subset (show Active F o k ⊆ ↑F from fun _ he => he.1))).image _
  by_contra h0
  obtain ⟨f,u,hfu,hu⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (hfin.isCompact_convexHull ℝ).isClosed h0
  rw [map_zero] at hfu
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Space).surjective f
  have all : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ d ∈ F, residual d (o+t • v) k < 0 := by
    rw [eventually_all_finset]
    intro d hd
    rcases (h.2.1 d hd).lt_or_eq with lt | eq
    · have hs := (div_lt_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) (hf d hd)) h.1)).mp lt
      have cont : Continuous (fun t : ℝ => residual d (o+t • v) k) := by
        unfold residual H
        fun_prop
      exact cont.continuousWithinAt (gt_mem_nhds (show residual d (o+(0:ℝ) • v) k < 0 by rw [zero_smul,add_zero]; exact sub_neg.mpr hs))
    exact descent d v (hf d hd) h.1 eq
      (hfu.trans (hu _ (subset_convexHull ℝ _ ⟨d,⟨hd,eq⟩,rfl⟩)))
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (o+t • v) 2 :=
    (show Continuous (fun t : ℝ => (o+t • v) 2) by fun_prop).continuousWithinAt (x := 0) (s := Ioi 0)
      (lt_mem_nhds (show (0:ℝ) < (o+(0:ℝ) • v) 2 by simpa using h.1))
  obtain ⟨t,ht,hr⟩ := (pos.and all).exists
  obtain ⟨d,hd,hk⟩ := h.2.2 _ ht
  exact (not_lt.mpr hk) ((div_lt_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ)<2)
    (hf d hd)) ht)).mpr (sub_neg.mp (hr d hd)))

theorem sparse (hf : ∀ d ∈ F, 0 < d.r) (h : Good F o k) :
    ∃ (ι : Type) (_ : Fintype ι) (d : ι → Disk) (w : ι → ℝ),
      Fintype.card ι ≤ 4 ∧ (∀ i, d i ∈ Active F o k) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • axisV (d i) o = 0 := by
  obtain ⟨ι,fi,z,w,hz,hi,hw,hs,he⟩ := eq_pos_convex_span_of_mem_convexHull (balance hf h)
  have hd : ∀ i, ∃ d ∈ Active F o k, axisV d o = z i := fun i => hz ⟨i,rfl⟩
  choose d hd heq using hd
  refine ⟨ι,fi,d,w,?_,hd,hw,hs,by simpa only [heq] using he⟩
  apply hi.card_le_finrank_succ.trans
  have hh := Submodule.finrank_le (vectorSpan ℝ (range z))
  simp [Space] at hh
  exact Nat.succ_le_succ hh
#print axioms sparse
end G
