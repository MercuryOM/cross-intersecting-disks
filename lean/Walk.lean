import Vertex
namespace G.Poly
noncomputable section
variable {rs : List Row} {s : ℝ} {v : Space}
theorem advance (fit : Fits rs s v) (w : Space) (hw : 0 ≤ inner ℝ v w)
    (hp : ∃ a ∈ rs, 0 < inner ℝ a.a.toS w) :
    ∃ y a, a ∈ rs ∧ 0 < inner ℝ a.a.toS w ∧ Fits rs s y ∧ Tight a s y ∧
    ‖v‖^2 ≤ ‖y‖^2 ∧ ∀ b : Row, inner ℝ b.a.toS w = 0 → Tight b s v → Tight b s y := by
  classical
  let A := rs.toFinset.filter (fun a => 0 < inner ℝ a.a.toS w)
  have nonempty : A.Nonempty := by simpa [A,Finset.Nonempty] using hp
  let delta := fun a : Row => (a.rhs s-inner ℝ a.a.toS v)/inner ℝ a.a.toS w
  obtain ⟨a,ha,small⟩ := A.exists_min_image delta nonempty
  simp only [A,Finset.mem_filter,List.mem_toFinset] at ha
  have h0 : 0 ≤ delta a := div_nonneg (sub_nonneg.mpr (fit _ ha.1)) ha.2.le
  refine ⟨v+delta a • w,a,ha.1,ha.2,?_,?_,?_,?_⟩
  · intro b hb
    rw [inner_add_right,real_inner_smul_right]
    rcases le_or_gt (inner ℝ b.a.toS w) 0 with z | z
    · linarith [fit b hb,mul_nonpos_of_nonneg_of_nonpos h0 z]
    have h := (le_div_iff₀ z).mp (small b (by simp [A,hb,z]))
    linarith
  · unfold Tight
    rw [inner_add_right,real_inner_smul_right]
    have t : delta a * inner ℝ a.a.toS w = a.rhs s-inner ℝ a.a.toS v :=
      div_mul_cancel₀ _ ha.2.ne'
    linarith
  · rw [norm_add_sq_real,real_inner_smul_right]
    linarith [mul_nonneg h0 hw,sq_nonneg ‖delta a • w‖]
  intro b e t
  unfold Tight at *
  rw [inner_add_right,real_inner_smul_right,e,mul_zero,add_zero,t]

theorem progress {p : V} {next : Row → Bool} (fit : Fits rs s v)
    (ok : step rs p next = true) :
    ∃ y a, dot a.a p ≠ 0 ∧ next a = true ∧ Fits rs s y ∧ Tight a s y ∧
    ‖v‖^2 ≤ ‖y‖^2 ∧ ∀ b : Row, dot b.a p = 0 → Tight b s v → Tight b s y := by
  simp only [step,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,Bool.or_eq_true,
    decide_eq_true_eq] at ok
  obtain ⟨⟨⟨i,hi,ip⟩,⟨j,hj,jn⟩⟩,ok⟩ := ok
  have dir : ∃ w : Space, 0 ≤ inner ℝ v w ∧ (∃ a ∈ rs, 0 < inner ℝ a.a.toS w) ∧
      ∀ b : Row, dot b.a p = 0 → inner ℝ b.a.toS w = 0 := by
    rcases le_total 0 (inner ℝ v p.toS) with pos | neg
    · refine ⟨p.toS,pos,⟨i,hi,?_⟩,?_⟩
      · rw [← dot_real];exact_mod_cast ip
      intro b h; rw [← dot_real,h,Int.cast_zero]
    refine ⟨-p.toS,by rw [inner_neg_right]; exact neg_nonneg.mpr neg,⟨j,hj,?_⟩,?_⟩
    · rw [inner_neg_right,← dot_real,neg_pos];exact_mod_cast jn
    intro b h; rw [inner_neg_right,← dot_real,h,Int.cast_zero,neg_zero]
  obtain ⟨w,hw,hh,perp⟩ := dir
  obtain ⟨y,a,ha,hp,fy,t,up,keep⟩ := advance fit w hw hh
  have non : dot a.a p ≠ 0 := fun e => hp.ne' (perp _ e)
  exact ⟨y,a,non,(ok _ ha).resolve_left non,fy,t,up,fun b e => keep b (perp b e)⟩

theorem check_ok {u : Fr} {p q : V} (hs : 0 ≤ s) (hu : Upper u s)
    (fit : Fits rs s v) (ok : check rs u p q = true) : ‖v‖^2 < 1+s^2 := by
  obtain ⟨x,a,_,h1,f1,t1,e1,_⟩ := progress fit ok
  obtain ⟨y,b,_,h2,f2,t2,e2,k2⟩ := progress f1 h1
  obtain ⟨z,c,n,h3,f3,t3,e3,k3⟩ := progress f2 h2
  exact lt_of_le_of_lt ((e1.trans e2).trans e3)
    (check3_ok hs hu f3 (k3 a (perp1 _ _) (k2 a (perp2 _ _) t1)) (k3 b (perp2 _ _) t2) t3 n h3)
#print axioms check_ok
end
end G.Poly
