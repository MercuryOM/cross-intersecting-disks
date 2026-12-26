import Mass
import Balance
namespace G
open Finset
noncomputable section
variable {ι : Type} [Fintype ι] {k : ℝ} {z : ι → Space} {w : ι → ℝ}

def Bnd (k m : ℝ) (c : ℕ) :=
  (c = 0 → m = 0) ∧ ∀ n : ℕ, c ≤ n → 0 < n →
  Cost k m n ≤ 0 ∧ (2 ≤ n → Cost k m n < 0)

theorem incompatible (hk : 1/3 ≤ k) (hk' : k < 1) {x y : ℝ} {a b : ℕ}
    (hx : Bnd k x a) (hy : Bnd k y b) (h : x+y=1) (hc : a+b ≤ 4) (hab : a ≤ b) :
    False := by
  have kp : 0 < k := by linarith
  have ha : a ≤ 2 := by omega
  interval_cases a
  · have t := (hy.2 4 (by omega) (by decide)).2 (by decide)
    norm_num [Cost,show y = 1 by linarith [hx.1 rfl]] at t
    linarith
  · have u := (hx.2 1 (by decide) (by decide)).1
    have v := (hy.2 3 (by omega) (by decide)).2 (by decide)
    norm_num [Cost] at u v
    have hy' : 1 ≤ (k+1)*y := by linarith [congrArg (fun t => (k+1)*t) h]
    linarith [mul_lt_mul_of_pos_left v (show 0 < k+1 by linarith),
      mul_le_mul_of_nonneg_left hy' (show 0 ≤ 7*k-1 by linarith),gap k hk hk']
  · have u := (hx.2 2 (by decide) (by decide)).2 (by decide)
    have v := (hy.2 2 (by omega) (by decide)).2 (by decide)
    norm_num [Cost] at u v
    linarith [congrArg (fun t => k*t) h]

theorem support (hk : 1/3 ≤ k) (hk' : k < 1) (hz : ∀ i, ‖z i‖ = 1)
    (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) (he : ∑ i, w i • z i = 0)
    (hc : Fintype.card ι ≤ 4) (color : ι → Bool)
    (other : ∀ i j, color i ≠ color j → -k ≤ inner ℝ (z i) (z j)) :
    ∃ i j, color i = color j ∧ inner ℝ (z i) (z j) ≤ 2*k - 1 := by
  classical
  by_contra! bad
  let A := fun b => univ.filter (fun i => color i = b)
  have bound (b : Bool) : Bnd k (∑ i ∈ A b, w i) (A b).card := by
    refine ⟨fun h => by rw [card_eq_zero.mp h,sum_empty], ?_⟩
    apply mass hk hk' hz hw hs he
    · intro i hi j hj
      exact bad i j ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
    intro i hi j hj
    exact other i j (fun e => hj (mem_filter.mpr ⟨mem_univ _,e.symm.trans (mem_filter.mp hi).2⟩))
  have hc' : (A false).card+(A true).card ≤ 4 := by
    have t := card_filter_add_card_filter_not (s := univ) (fun i => color i = false)
    simpa [A,← t] using (show (A false).card+(A true).card ≤ 4 by
      simp [A] at t ⊢; omega)
  have h : (∑ i ∈ A false, w i)+(∑ i ∈ A true, w i) = 1 := by
    simpa [A,hs] using sum_filter_add_sum_filter_not univ (fun i => color i = false) w
  rcases le_total (A false).card (A true).card with r | r
  · exact incompatible hk hk' (bound _) (bound _) h hc' r
  exact incompatible hk hk' (bound true) (bound false) (by rwa [add_comm]) (by omega) r
#print axioms support
end
end G
