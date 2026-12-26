import Raw
import Walk
import Layout
namespace G.Poly
noncomputable section
open Finset
open scoped Classical
def Ray.site (a : Ray) := ‖a.v.toS‖⁻¹ • a.v.toS
def Four.sites (p : Four) : Finset Space := {p.a.site,p.b.site,p.c.site,p.d.site}

theorem ray_bounds {a : Ray} (h : a.ok) : 0 < ‖a.v.toS‖ ∧ ‖a.v.toS‖ ≤ a.t := by
  have l : (0:ℝ) < dot a.v a.v := by exact_mod_cast h.1
  have r : (dot a.v a.v:ℝ) ≤ (a.t:ℝ)^2 := by exact_mod_cast h.2.2.1
  rw [dot_self] at l r
  exact ⟨by nlinarith [norm_nonneg a.v.toS],(sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast h.2.1)).mp r⟩

theorem ray_unit {a : Ray} (h : a.ok) : ‖a.site‖ = 1 := by
  simp [Ray.site,norm_smul,(ray_bounds h).1.ne']

theorem sites_ok {p : Four} (h : p.ok) : ValidSites p.sites := by
  refine ⟨card_le_four,?_⟩
  intro v hv
  simp only [Four.sites,mem_insert,mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ray_unit h.1
  · exact ray_unit h.2.1
  · exact ray_unit h.2.2.1
  exact ray_unit h.2.2.2.1

theorem ray_le {a : Ray} {s : ℝ} {v : Space} (h : a.ok) (hs : 0 ≤ s)
    (lt : inner ℝ v a.site < s) : inner ℝ a.v.toS v < (a.t:ℝ)*s := by
  rw [Ray.site,real_inner_smul_right,inv_mul_lt_iff₀ (ray_bounds h).1,real_inner_comm] at lt
  exact lt.trans_le (mul_le_mul_of_nonneg_right (ray_bounds h).2 hs)

theorem surround {p : Four} (h : p.ok) (v : Space) : Hits p.sites v 0 := by
  by_contra miss
  have bad (a : Ray) (ha : a.ok) (hp : a.site ∈ p.sites) :
      (a.w:ℝ)*inner ℝ a.v.toS v < 0 := by
    have t := ray_le ha (le_refl (0:ℝ))
      (lt_of_not_ge (show ¬0 ≤ inner ℝ v a.site from fun z => miss ⟨_,hp,z⟩))
    rw [mul_zero] at t
    exact mul_neg_of_pos_of_neg (by exact_mod_cast ha.2.2.2) t
  obtain ⟨a,b,c,d,e,f,g⟩ := h
  have h1 := bad _ a (by simp [Four.sites])
  have h2 := bad _ b (by simp [Four.sites])
  have h3 := bad _ c (by simp [Four.sites])
  have h4 := bad _ d (by simp [Four.sites])
  have hx := congrArg (fun x : ℤ => (x:ℝ)*v 0) e
  have hy := congrArg (fun x : ℤ => (x:ℝ)*v 1) f
  have hz := congrArg (fun x : ℤ => (x:ℝ)*v 2) g
  simp [inner3,V.toS,vec] at h1 h2 h3 h4
  push_cast at hx hy hz
  linarith only [h1,h2,h3,h4,hx,hy,hz]

theorem missed {p : Four} (h : p.ok) {v : Space} {s : ℝ} (hs : 0 < s)
    (miss : ¬Hits p.sites v s) : Fits p.rows s v := by
  have bad (a : Ray) (ha : a.ok) (hp : a.site ∈ p.sites) :
      inner ℝ a.row.a.toS v ≤ a.row.rhs s := by
    have t := ray_le ha hs.le
      (lt_of_not_ge (show ¬s ≤ inner ℝ v a.site from fun z => miss ⟨_,hp,z⟩))
    simpa [Ray.row,Row.rhs] using t.le
  intro a ha
  simp only [Four.rows,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact bad _ h.1 (by simp [Four.sites])
  · exact bad _ h.2.1 (by simp [Four.sites])
  · exact bad _ h.2.2.1 (by simp [Four.sites])
  exact bad _ h.2.2.2.1 (by simp [Four.sites])
end
end G.Poly

