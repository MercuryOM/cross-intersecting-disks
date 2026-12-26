import Clip
namespace G.Poly
noncomputable section
def V.toS (v : V) := vec v.x v.y v.z
def Row.rhs (a : Row) (s : ℝ) := (a.b:ℝ)+a.c*s
def Fits (rs : List Row) (s : ℝ) (v : Space) :=
  ∀ a ∈ rs, inner ℝ a.a.toS v ≤ a.rhs s
def Tight (a : Row) (s : ℝ) (v : Space) :=
  inner ℝ a.a.toS v = a.rhs s
theorem dot_real (u v : V) : (dot u v : ℝ) = inner ℝ u.toS v.toS := by
  simp [dot,inner3,V.toS,vec]
theorem dot_self (v : V) : (dot v v : ℝ) = ‖v.toS‖^2 := by rw [dot_real,real_inner_self_eq_norm_sq]
theorem perp1 (a b : V) : dot a (cross a b) = 0 := by simp [dot,cross];ring
theorem perp2 (a b : V) : dot b (cross a b) = 0 := by simp [dot,cross];ring
def solve (a b c : Row) (j p q r : ℤ) :=
  comb (j*p) (j*q) (j*r) (cross b.a c.a) (cross c.a a.a) (cross a.a b.a)

set_option maxHeartbeats 2500000
theorem cramer {a b c : Row} {v : Space} {s : ℝ} (j : ℤ)
    (ha : Tight a s v) (hb : Tight b s v) (hc : Tight c s v) :
    (solve a b c j a.b b.b c.b).toS + s • (solve a b c j a.c b.c c.c).toS =
      ((j*dot c.a (cross a.a b.a):ℤ):ℝ) • v := by
  unfold Tight at ha hb hc
  ext i
  have hh := congrArg (fun t : ℝ => t) (show (j:ℝ)*((cross b.a c.a).toS i*a.rhs s +
      (cross c.a a.a).toS i*b.rhs s+(cross a.a b.a).toS i*c.rhs s) =
    (j:ℝ)*((cross b.a c.a).toS i*inner ℝ a.a.toS v +
      (cross c.a a.a).toS i*inner ℝ b.a.toS v+(cross a.a b.a).toS i*inner ℝ c.a.toS v) by
        rw [ha,hb,hc])
  fin_cases i <;> simp [V.toS,vec,solve,comb,cross,dot,Row.rhs,inner3] at hh ⊢ <;> rcases hh with hh | rfl
  all_goals first | (solve | simp) | linear_combination (j:ℝ)*hh

theorem clipped {rs : List Row} {u : Fr} {s : ℝ} {v : Space} {F H : V} {D : ℤ}
    (hs : 0 ≤ s) (hu : Upper u s) (h : Fits rs s v) (hd : 0 < D)
    (e : F.toS+s • H.toS = (D:ℝ) • v)
    (ok : clip F H D ⟨0,1⟩ u rs = true) : ‖v‖^2 < 1+s^2 := by
  have d : (0:ℝ) < D := by exact_mod_cast hd
  have fit : ∀ a ∈ rs, Feasible F H D s a := by
    intro a ha
    have he := congrArg (inner ℝ a.a.toS) e
    simp only [inner_add_right,real_inner_smul_right] at he
    unfold Feasible
    push_cast
    rw [dot_real,dot_real]
    have hf := h a ha
    unfold Row.rhs at hf
    linarith only [he,mul_le_mul_of_nonneg_left hf d.le]
  have g := clip_ok (show Lower ⟨0,1⟩ s by simpa [Lower]) hu ok fit
  push_cast at g
  rw [dot_self,dot_self,dot_real] at g
  have he := congrArg (fun x : Space => ‖x‖^2) e
  simp only [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right] at he
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (D:ℝ))
  linarith only [g,he]

theorem check3_ok {rs : List Row} {u : Fr} {s : ℝ} {v : Space} {a b c : Row}
    (hs : 0 ≤ s) (hu : Upper u s) (h : Fits rs s v)
    (ha : Tight a s v) (hb : Tight b s v) (hc : Tight c s v)
    (hd : dot c.a (cross a.a b.a) ≠ 0)
    (ok : check3 rs u a b c = true) : ‖v‖^2 < 1+s^2 := by
  let d := dot c.a (cross a.a b.a)
  let j : ℤ := if d < 0 then -1 else 1
  have hj : 0 < j*d := by
    change d ≠ 0 at hd
    unfold j
    split <;> simp <;> omega
  exact clipped hs hu h hj (cramer j ha hb hc) ok
end
end G.Poly



