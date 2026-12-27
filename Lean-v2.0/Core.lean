import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
open Finset
namespace G
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Space := EuclideanSpace ℝ (Fin 3)
def pt (a b : ℝ) : Plane := !₂[a,b]
def vec (a b c : ℝ) : Space := !₂[a,b,c]

structure Disk where
  x : ℝ
  y : ℝ
  r : ℝ
  valid : 0 ≤ r

def Disk.center (d : Disk) := pt d.x d.y
def Disk.body (d : Disk) := Metric.closedBall d.center d.r
def Cross (R B : Finset Disk) :=
  ∀ d ∈ R, ∀ e ∈ B, (d.body ∩ e.body).Nonempty
def Pierce (k : ℕ) (F : Finset Disk) :=
  ∃ P : Finset Plane, P.card ≤ k ∧ ∀ d ∈ F, ∃ p ∈ P, p ∈ d.body
def Claim (k : ℕ) := ∀ R B : Finset Disk, Cross R B → Pierce k R ∨ Pierce k B

theorem mem (p : Plane) (d : Disk) :
    p ∈ d.body ↔ (p 0 - d.x)^2 + (p 1 - d.y)^2 ≤ d.r^2 := by
  rw [Disk.body, Metric.mem_closedBall, dist_eq_norm,
    ← sq_le_sq₀ (norm_nonneg _) d.valid, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Disk.center, pt, Real.norm_eq_abs]

theorem cross_symm {R B : Finset Disk} (h : Cross R B) : Cross B R := by
  intro b hb r hr
  rw [Set.inter_comm]
  exact h r hr b hb

theorem common {F : Finset Disk} (p : Plane) (h : ∀ d ∈ F, p ∈ d.body) : Pierce 4 F :=
  ⟨{p}, by simp, fun d hd => ⟨p, by simp, h d hd⟩⟩

theorem positive {R B : Finset Disk} (h : Cross R B) (hb : ¬ Pierce 4 B) :
    ∀ d ∈ R, 0 < d.r := by
  intro d hd
  refine d.valid.lt_of_ne (fun he => hb (common d.center ?_))
  intro e he'
  obtain ⟨p, hp, hp'⟩ := h d hd e he'
  simp [Disk.body, ← he] at hp
  exact hp ▸ hp'

theorem indexed {k : ℕ} (H : Claim k) {ι κ : Type*} [Finite ι] [Finite κ]
    (R : ι → Disk) (B : κ → Disk) (h : ∀ i j, ((R i).body ∩ (B j).body).Nonempty) :
    (∃ P : Finset Plane, P.card ≤ k ∧ ∀ i, ∃ p ∈ P, p ∈ (R i).body) ∨
    (∃ P : Finset Plane, P.card ≤ k ∧ ∀ i, ∃ p ∈ P, p ∈ (B i).body) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  have hc : Cross (univ.image R) (univ.image B) := by
    simpa [Cross] using h
  simpa [Pierce] using H _ _ hc

theorem inner3 (x y : Space) : inner ℝ x y = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
  ring

theorem norm3 (x : Space) : ‖x‖^2 = x 0^2+x 1^2+x 2^2 := by
  rw [← real_inner_self_eq_norm_sq, inner3]
  ring

end G
