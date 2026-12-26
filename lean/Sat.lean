import Core
namespace G.Lower
set_option maxHeartbeats 6000000
def Few (P : ℕ → Bool) : Prop :=
  ((((((P 1 → P 2 → False) ∧ (P 1 → P 3 → False)) ∧ ((P 1 → P 4 → False) ∧ (P 1 → P 5 → False))) ∧ (((P 1 → P 6 → False) ∧ (P 1 → P 7 → False)) ∧ ((P 1 → P 8 → False) ∧ ((P 1 → P 9 → False) ∧ (P 2 → P 3 → False))))) ∧ ((((P 2 → P 4 → False) ∧ (P 2 → P 5 → False)) ∧ ((P 2 → P 6 → False) ∧ (P 2 → P 7 → False))) ∧ (((P 2 → P 8 → False) ∧ (P 2 → P 9 → False)) ∧ ((P 3 → P 4 → False) ∧ ((P 3 → P 5 → False) ∧ (P 3 → P 6 → False)))))) ∧ (((((P 3 → P 7 → False) ∧ (P 3 → P 8 → False)) ∧ ((P 3 → P 9 → False) ∧ (P 4 → P 5 → False))) ∧ (((P 4 → P 6 → False) ∧ (P 4 → P 7 → False)) ∧ ((P 4 → P 8 → False) ∧ ((P 4 → P 9 → False) ∧ (P 5 → P 6 → False))))) ∧ ((((P 5 → P 7 → False) ∧ (P 5 → P 8 → False)) ∧ ((P 5 → P 9 → False) ∧ (P 6 → P 7 → False))) ∧ (((P 6 → P 8 → False) ∧ (P 6 → P 9 → False)) ∧ ((P 7 → P 8 → False) ∧ ((P 7 → P 9 → False) ∧ (P 8 → P 9 → False)))))))
def Outer (P : ℕ → Bool) : Prop :=
  ((((((P 1 → P 2 → P 3 → False) ∧ (P 1 → P 2 → P 4 → False)) ∧ ((P 1 → P 2 → P 5 → False) ∧ (P 1 → P 2 → P 7 → False))) ∧ (((P 1 → P 3 → P 4 → False) ∧ (P 1 → P 3 → P 7 → False)) ∧ ((P 1 → P 3 → P 9 → False) ∧ (P 1 → P 4 → P 5 → False)))) ∧ ((((P 1 → P 4 → P 6 → False) ∧ (P 1 → P 4 → P 7 → False)) ∧ ((P 1 → P 5 → P 9 → False) ∧ (P 1 → P 7 → P 8 → False))) ∧ (((P 1 → P 7 → P 9 → False) ∧ (P 2 → P 3 → P 6 → False)) ∧ ((P 2 → P 3 → P 8 → False) ∧ (P 2 → P 5 → P 6 → False))))) ∧ (((((P 2 → P 5 → P 8 → False) ∧ (P 2 → P 6 → P 7 → False)) ∧ ((P 2 → P 7 → P 8 → False) ∧ (P 3 → P 4 → P 6 → False))) ∧ (((P 3 → P 4 → P 8 → False) ∧ (P 3 → P 6 → P 9 → False)) ∧ ((P 3 → P 8 → P 9 → False) ∧ (P 4 → P 5 → P 6 → False)))) ∧ ((((P 4 → P 5 → P 7 → False) ∧ (P 4 → P 5 → P 8 → False)) ∧ ((P 4 → P 6 → P 7 → False) ∧ (P 4 → P 7 → P 8 → False))) ∧ (((P 4 → P 7 → P 9 → False) ∧ (P 5 → P 6 → P 9 → False)) ∧ ((P 5 → P 8 → P 9 → False) ∧ ((P 6 → P 7 → P 9 → False) ∧ (P 7 → P 8 → P 9 → False)))))))
def Inside (P : ℕ → Bool) : Prop :=
  (((P 0 = true ∨ P 10 = true) ∨ (P 11 = true ∨ (P 12 = true ∨ P 13 = true))) ∨ ((P 14 = true ∨ P 15 = true) ∨ (P 16 = true ∨ (P 17 = true ∨ P 18 = true))))
def Valid (P : ℕ → Bool) : Prop :=
  Outer P ∧ (Inside P → Few P) ∧ ((((P 0 → P 1 → P 10 → False) ∧ (P 0 → P 2 → P 11 → False)) ∧ ((P 0 → P 3 → P 12 → False) ∧ (P 0 → P 4 → P 13 → False))) ∧ (((P 0 → P 5 → P 14 → False) ∧ (P 0 → P 6 → P 15 → False)) ∧ ((P 0 → P 7 → P 16 → False) ∧ ((P 0 → P 8 → P 17 → False) ∧ (P 0 → P 9 → P 18 → False)))))
def Cover (P Q R : ℕ → Bool) : Prop :=
  (((((P 0 ∨ Q 0 ∨ R 0) ∧ (P 1 ∨ Q 1 ∨ R 1)) ∧ ((P 2 ∨ Q 2 ∨ R 2) ∧ (P 3 ∨ Q 3 ∨ R 3))) ∧ (((P 4 ∨ Q 4 ∨ R 4) ∧ (P 5 ∨ Q 5 ∨ R 5)) ∧ ((P 6 ∨ Q 6 ∨ R 6) ∧ ((P 7 ∨ Q 7 ∨ R 7) ∧ (P 8 ∨ Q 8 ∨ R 8))))) ∧ ((((P 9 ∨ Q 9 ∨ R 9) ∧ (P 10 ∨ Q 10 ∨ R 10)) ∧ ((P 11 ∨ Q 11 ∨ R 11) ∧ ((P 12 ∨ Q 12 ∨ R 12) ∧ (P 13 ∨ Q 13 ∨ R 13)))) ∧ (((P 14 ∨ Q 14 ∨ R 14) ∧ (P 15 ∨ Q 15 ∨ R 15)) ∧ ((P 16 ∨ Q 16 ∨ R 16) ∧ ((P 17 ∨ Q 17 ∨ R 17) ∧ (P 18 ∨ Q 18 ∨ R 18))))))
theorem two (P Q : ℕ → Bool) (a : Outer P) (b : Outer Q)
    (h : ((((P 1 ∨ Q 1) ∧ (P 2 ∨ Q 2)) ∧ ((P 3 ∨ Q 3) ∧ (P 4 ∨ Q 4))) ∧ (((P 5 ∨ Q 5) ∧ (P 6 ∨ Q 6)) ∧ ((P 7 ∨ Q 7) ∧ ((P 8 ∨ Q 8) ∧ (P 9 ∨ Q 9)))))) : False := by
  unfold Outer at *
  grind only
theorem few (P Q R : ℕ → Bool) (a : Few P) (b : Few Q) (c : Outer R)
    (h : Cover P Q R) : False := by
  unfold Few at *
  unfold Outer at *
  unfold Cover at *
  grind only

theorem one (P Q R : ℕ → Bool) (a : Valid P) (b : Valid Q) (c : Valid R)
    (h : Cover P Q R) (p : Inside P) : False := by
  by_cases q : Inside Q
  · exact few _ _ _ (a.2.1 p) (b.2.1 q) c.1 h
  by_cases r : Inside R
  · apply few _ _ _ (a.2.1 p) (c.2.1 r) b.1
    unfold Cover at *
    grind only
  apply two _ _ b.1 c.1
  have u := a.2.2
  clear a b c
  unfold Inside at *
  unfold Cover at *
  grind only

theorem impossible (P Q R : ℕ → Bool) (a : Valid P) (b : Valid Q) (c : Valid R)
    (h : ∀ i : ℕ, i < 19 → P i ∨ Q i ∨ R i) : False := by
  have H : Cover P Q R := ⟨⟨⟨⟨h 0 (by decide),
    h 1 (by decide)⟩,
    ⟨h 2 (by decide),
    h 3 (by decide)⟩⟩,
    ⟨⟨h 4 (by decide),
    h 5 (by decide)⟩,
    ⟨h 6 (by decide),
    ⟨h 7 (by decide),
    h 8 (by decide)⟩⟩⟩⟩,
    ⟨⟨⟨h 9 (by decide),
    h 10 (by decide)⟩,
    ⟨h 11 (by decide),
    ⟨h 12 (by decide),
    h 13 (by decide)⟩⟩⟩,
    ⟨⟨h 14 (by decide),
    h 15 (by decide)⟩,
    ⟨h 16 (by decide),
    ⟨h 17 (by decide),
    h 18 (by decide)⟩⟩⟩⟩⟩
  rcases h 0 (by decide) with p | q | r
  · exact one _ _ _ a b c H (by unfold Inside; grind only)
  · exact one _ _ _ b a c (by unfold Cover at *; grind only) (by unfold Inside; grind only)
  · exact one _ _ _ c a b (by unfold Cover at *; grind only) (by unfold Inside; grind only)
#print axioms impossible
end G.Lower
