import Complete
namespace G
noncomputable section
open Metric
/-- The two families can have unrelated finite index types, including empty types. -/
theorem colorful_disks {ι κ : Type*} [Finite ι] [Finite κ]
    (c : ι → EuclideanSpace ℝ (Fin 2)) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (d : κ → EuclideanSpace ℝ (Fin 2)) (s : κ → ℝ) (hs : ∀ j, 0 ≤ s j)
    (cross : ∀ i j, (closedBall (c i) (r i) ∩ closedBall (d j) (s j)).Nonempty) :
    (∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card ≤ 4 ∧
      ∀ i, ∃ p ∈ P, p ∈ closedBall (c i) (r i)) ∨
    (∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card ≤ 4 ∧
      ∀ j, ∃ p ∈ P, p ∈ closedBall (d j) (s j)) := by
  let R : ι → Disk := fun i => ⟨c i 0,c i 1,r i,hr i⟩
  let B : κ → Disk := fun j => ⟨d j 0,d j 1,s j,hs j⟩
  have restore (v : Plane) : pt (v 0) (v 1) = v := by
    ext k; fin_cases k <;> simp [pt]
  have hR (i) : (R i).body = closedBall (c i) (r i) := by
    simp only [Disk.body,Disk.center,R,restore]
  have hB (j) : (B j).body = closedBall (d j) (s j) := by
    simp only [Disk.body,Disk.center,B,restore]
  simpa only [hR,hB] using indexed upper R B (by simpa only [hR,hB] using cross)

/-- Use these same disks in both colors. The lower bound does not use the upper bound. -/
theorem witness :
    ∃ (c : Fin 19 → EuclideanSpace ℝ (Fin 2)) (r : Fin 19 → ℝ), (∀ i, 0 < r i) ∧
      (∀ i j, (closedBall (c i) (r i) ∩ closedBall (c j) (r j)).Nonempty) ∧
      ¬ ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card ≤ 3 ∧
        ∀ i, ∃ p ∈ P, p ∈ closedBall (c i) (r i) := by
  classical
  let D : Fin 19 → Disk := fun i => (Lower.D i).toD
  have memD (i : Fin 19) : D i ∈ Lower.F :=
    Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
  refine ⟨fun i => (D i).center,fun i => (D i).r,?_,fun i j => Lower.cross _ (memD i) _ (memD j),?_⟩
  · have h : ∀ i : Fin 19, 0 < (Lower.D i).r := by decide +kernel
    intro i
    exact abs_pos.mpr (ne_of_gt (by exact_mod_cast h i : (0:ℝ) < (Lower.D i).r))
  rintro ⟨P,hP,h⟩
  apply Lower.noThree
  refine ⟨P,hP,?_⟩
  intro a ha
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
  exact h ⟨i,Finset.mem_range.mp hi⟩

theorem witness_exact : Pierce 4 Lower.F ∧ ¬ Pierce 3 Lower.F :=
  ⟨(upper _ _ Lower.cross).elim id id,Lower.noThree⟩
#check colorful_disks
#print axioms colorful_disks
#print axioms witness
#print axioms witness_exact
end
end G
