import Mathlib.Analysis.InnerProductSpace.PiL2
/- Standalone statement. Families are finite sets of actual subsets, not codes. -/
namespace AuditG
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev Family := Set (Set E)
def Disks (F : Family) : Prop :=
  F.Finite ∧ ∀ D ∈ F, ∃ c : E, ∃ r : ℝ, 0 ≤ r ∧ D = Metric.closedBall c r
def Positive (F : Family) : Prop :=
  F.Finite ∧ ∀ D ∈ F, ∃ c : E, ∃ r : ℝ, 0 < r ∧ D = Metric.closedBall c r
def Cross (F H : Family) : Prop :=
  ∀ D ∈ F, ∀ C ∈ H, (D ∩ C).Nonempty
def Pierce (n : ℕ) (F : Family) : Prop :=
  ∃ p : Fin n → E, ∀ D ∈ F, ∃ i, p i ∈ D
def Upper : Prop :=
  ∀ F H : Family, Disks F → Disks H → Cross F H → Pierce 4 F ∨ Pierce 4 H
def Sharp : Prop :=
  ∃ F H : Family, Positive F ∧ Positive H ∧ Cross F H ∧ ¬ (Pierce 3 F ∨ Pierce 3 H)
end AuditG
