import Rays
import Cover
namespace G.Poly
noncomputable section
variable {l r d e a b c f : ℕ} {p : Four} {q : Bool} {t : ℤ}
  {v : Space} {s : ℝ}

theorem cot_upper (hl : 0 < l) (h : s ≤ ct l) : Upper ⟨ca l,sa l⟩ s := by
  have pl : 0 < (l:ℝ) := by exact_mod_cast hl
  have j : ct l = (100000000-(l:ℝ)^2)/(20000*l) := by
    unfold ct co si
    field_simp
  rw [j,le_div_iff₀ (by positivity),mul_comm] at h
  constructor
  · simp [sa]; omega
  simpa [ca,sa] using h

theorem cap_ok {j : ℕ} (h : co r*s-si r ≤ co j*v 0-si j*|v 2|)
    (i : ℤ) (hi : (i:ℝ)*v 2 ≤ |v 2|) :
    inner ℝ (cap r j i).a.toS v ≤ (cap r j i).rhs s := by
  have z : 0 ≤ si j := by unfold si; positivity
  have w : co r*s-si r ≤ co j*v 0-si j*((i:ℝ)*v 2) := by
    linarith [mul_le_mul_of_nonneg_left hi z]
  unfold co si at w
  field_simp at w
  simp [inner3,cap,V.toS,vec,Row.rhs,sa,ca,da]
  linarith only [w]

theorem checked {rs : List Row} (hl : 0 < l) (hp : p.ok)
    (pass : both p l r d e rs = true) (h : Test l r d e v s) (hf : Fits rs s v) :
    Hits p.sites v s := by
  by_contra miss
  obtain ⟨eq,pos,up,j,he,h⟩ := h
  have ok : sys p l r j rs = true := by
    rw [both,Bool.and_eq_true] at pass
    rcases he with rfl | rfl
    · exact pass.1
    exact pass.2
  apply (not_lt.mpr eq.ge)
  apply check_ok pos.le (cot_upper hl up) _ ok
  intro a ha
  simp only [List.mem_append,List.mem_cons] at ha
  rcases ha with u | rfl | rfl | u
  · exact missed hp pos miss a u
  · exact cap_ok h (-1) (by simpa using neg_le_abs (v 2))
  · exact cap_ok h 1 (by simpa using le_abs_self (v 2))
  exact hf a u

theorem useD (ok : verifyD l r d e p = true) : DSafe l r d e := by
  simp only [verifyD,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨p.sites,sites_ok ok.1.2,surround ok.1.2,fun _ _ test _ =>
    checked ok.1.1 ok.1.2 ok.2 test (by simp [Fits])⟩

theorem neg_eq (q : Bool) (a b : ℕ) :
    (negX q a b).toS = (-(scale:ℝ)) • face q (unit a) (unit b) := by
  ext i
  fin_cases i <;> cases q <;> norm_num [negX,V.toS,vec,face,unit,scale] <;> ring

theorem extra_ok (h : 0 ≤ t ∧ dot (negX q a b) (negX q a b)-scale^2 ≤ t^2)
    (g : s ≤ score (anchor q) v (face q (unit a) (unit b))) :
    Fits [edge q a b t] s v := by
  have hp : 0 < (scale:ℝ) := by norm_num [scale]
  have hh : (dot (negX q a b) (negX q a b):ℝ) - (scale:ℝ)^2 ≤ (t:ℝ)^2 := by exact_mod_cast h.2
  rw [dot_self,neg_eq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq] at hh
  have le : (scale:ℝ) * ‖face q (unit a) (unit b) - anchor q‖ ≤ t := by
    apply (sq_le_sq₀ (by positivity) (by exact_mod_cast h.1)).mp
    rw [mul_pow,anchor_dist]
    linarith only [hh]
  intro a' ha
  rw [List.mem_singleton] at ha
  subst a'
  simp only [edge,neg_eq,real_inner_smul_left,Row.rhs,Int.cast_neg]
  unfold score at g
  linarith only [le,mul_le_mul_of_nonneg_left g hp.le]

theorem corner_hit (hl : 0 < l) (hp : p.ok) (h : Test l r d e v s)
    (ok : cornerOK p q l r d e a b t = true)
    (g : s ≤ score (anchor q) v (face q (unit a) (unit b))) : Hits p.sites v s := by
  simp only [cornerOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact checked hl hp ok.2 h (extra_ok ok.1 g)

theorem useF {x y z w : ℤ} (ok : verifyF q l r d e a b c f p x y z w = true) :
    FSafe q l r d e a b c f := by
  simp only [verifyF,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hl,hp⟩,ac⟩,af⟩,bc⟩,bf⟩ := ok
  refine ⟨p.sites,sites_ok hp,surround hp,?_⟩
  rintro v s h ⟨i,j,hi,hj,g⟩
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact corner_hit hl hp h ac g
  · exact corner_hit hl hp h af g
  · exact corner_hit hl hp h bc g
  exact corner_hit hl hp h bf g
#print axioms useD
#print axioms useF
end
end G.Poly
