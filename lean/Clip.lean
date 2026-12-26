import Poly
namespace G.Poly
noncomputable section
def Lower (l : Fr) (s : ℝ) := 0 < (l.d:ℝ) ∧ (l.n:ℝ) ≤ l.d*s
def Upper (u : Fr) (s : ℝ) := 0 < (u.d:ℝ) ∧ (u.d:ℝ)*s ≤ u.n

theorem lin {l u : Fr} {s : ℝ} (hl : Lower l s) (hu : Upper u s) (a b : ℝ)
    (x : 0 < a*l.n+b*l.d) (y : 0 < a*u.n+b*u.d) : 0 < a*s+b := by
  rcases le_total 0 a with h | h
  · apply pos_of_mul_pos_right _ hl.1.le
    linarith [mul_le_mul_of_nonneg_left hl.2 h]
  apply pos_of_mul_pos_right _ hu.1.le
  linarith [mul_le_mul_of_nonpos_left hu.2 h]

theorem bilin {l u : Fr} {s : ℝ} (hl : Lower l s) (hu : Upper u s) (a b c : ℤ)
    (x : 0 < bil a b c l l) (y : 0 < bil a b c l u) (z : 0 < bil a b c u u) :
    0 < (a:ℝ)*s^2+2*b*s+c := by
  unfold bil at *
  have aux (i j : Fr) (h : 0 < a*i.n*j.n+b*(i.n*j.d+i.d*j.n)+c*i.d*j.d) :
      (0:ℝ) < (a:ℝ)*i.n*j.n+b*((i.n:ℝ)*j.d+i.d*(j.n:ℝ))+c*(i.d:ℝ)*j.d := by exact_mod_cast h
  have h1 := lin hl hu ((a:ℝ)*l.n+b*l.d) ((b:ℝ)*l.n+c*l.d)
    (by linarith only [aux l l x]) (by linarith only [aux l u y])
  have h2 := lin hl hu ((a:ℝ)*u.n+b*u.d) ((b:ℝ)*u.n+c*u.d)
    (by linarith only [aux l u y]) (by linarith only [aux u u z])
  have h3 := lin hl hu ((a:ℝ)*s+b) ((b:ℝ)*s+c) (by linarith only [h1]) (by linarith only [h2])
  linarith only [h3]

def Feasible (F H : V) (D : ℤ) (s : ℝ) (row : Row) :=
  ((dot row.a H-D*row.c:ℤ):ℝ)*s ≤ ((D*row.b-dot row.a F:ℤ):ℝ)

set_option maxHeartbeats 1000000
theorem clip_ok {F H : V} {D : ℤ} {l u : Fr} {s : ℝ} (hl : Lower l s) (hu : Upper u s)
    {rs : List Row} (h : clip F H D l u rs = true) (feas : ∀ row ∈ rs, Feasible F H D s row) :
    0 < ((D*D-dot H H:ℤ):ℝ)*s^2 + 2*((-dot F H:ℤ):ℝ)*s + ((D*D-dot F F:ℤ):ℝ) := by
  induction rs generalizing l u with
  | nil =>
    simp only [clip,Bool.and_eq_true,decide_eq_true_eq] at h
    exact bilin hl hu _ _ _ h.1.1 h.1.2 h.2
  | cons row tail ih =>
    let g := dot row.a H-D*row.c
    let t := D*row.b-dot row.a F
    have f : (g:ℝ)*s ≤ t := feas row (by simp)
    have rest := fun a (ha : a ∈ tail) => feas a (List.mem_cons_of_mem _ ha)
    rw [clip] at h
    change (if 0 < g then _ else _) = true at h
    split at h
    · rename_i gp
      have pos : (0:ℝ) < g := by exact_mod_cast gp
      have ne : ¬t*l.d < g*l.n := by
        intro et
        have lt : (t:ℝ)*l.d < (g:ℝ)*l.n := by exact_mod_cast et
        linarith only [lt,mul_le_mul_of_nonneg_left hl.2 pos.le,mul_le_mul_of_nonneg_right f hl.1.le]
      rw [ite_eq_right ne] at h
      apply ih hl _ h rest
      split
      · exact ⟨pos,f⟩
      exact hu
    split at h
    · rename_i gn
      have neg : (g:ℝ) < 0 := by exact_mod_cast gn
      have ne : ¬g*u.n > t*u.d := by
        intro et
        have lt : (t:ℝ)*u.d < (g:ℝ)*u.n := by exact_mod_cast et
        linarith only [lt,mul_le_mul_of_nonpos_left hu.2 neg.le,mul_le_mul_of_nonneg_right f hu.1.le]
      rw [ite_eq_right ne] at h
      apply ih _ hu h rest
      split
      · change Lower ⟨-t,-g⟩ s
        constructor <;> simp only [Int.cast_neg] <;> linarith
      exact hl
    rename_i np nn
    have eq : g = 0 := le_antisymm (not_lt.mp np) (not_lt.mp nn)
    rw [eq,Int.cast_zero,zero_mul] at f
    have t0 : 0 ≤ t := by exact_mod_cast f
    apply ih hl hu _ rest
    change (decide (t < 0) || clip F H D l u tail) = true at h
    simpa only [decide_eq_false (not_lt.mpr t0),Bool.false_or] using h
end
end G.Poly

