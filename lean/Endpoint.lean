import Switch
namespace G
noncomputable section
def co (i : ℕ) : ℝ := (100000000-(i:ℝ)^2)/(100000000+(i:ℝ)^2)
def si (i : ℕ) : ℝ := (20000*(i:ℝ))/(100000000+(i:ℝ)^2)
def ct (i : ℕ) := co i / si i
def unit (i : ℕ) : ℝ := (i:ℝ)/1024

theorem code (i : ℕ) : co i ^2 + si i ^2 = 1 := by
  unfold co si
  field_simp
  ring

theorem endpoint {C S l r u v x z : ℝ} (hl : l ≤ C) (hr : C ≤ r)
    (hs : 0 ≤ S) (hz : 0 ≤ z) (e : C^2+S^2=1) (el : l^2+u^2=1) (er : r^2+v^2=1) :
    C*x-S*z ≤ l*x-u*z ∨ C*x-S*z ≤ r*x-v*z := by
  obtain ⟨t,ht,ht',he⟩ := scalar hl hr
  have bound := mix r l v u t ht ht'
  have hh : t*v+(1-t)*u ≤ S := by
    rw [el,er,add_comm (t*r),← he] at bound
    nlinarith
  have hle : C*x-S*z ≤ t*(r*x-v*z)+(1-t)*(l*x-u*z) := by
    rw [he]; linarith [mul_le_mul_of_nonneg_right hh hz]
  by_contra! bad
  have tt : (0:ℝ) ≤ 1-t := by linarith
  rcases ht.eq_or_lt with zt | zt
  · rw [← zt] at hle; linarith [bad.1]
  linarith [mul_le_mul_of_nonneg_left bad.1.le tt,mul_lt_mul_of_pos_left bad.2 zt]

theorem relax {r : ℕ} (hc : 0 ≤ co r) (hs : 0 < si r)
    {m s : ℝ} (h : ct r ≤ m) (hpos : 0 ≤ s) :
    co r*s-si r ≤ (m*s-1)/rad m := by
  have q := (div_le_iff₀ hs).mp h
  have hm : 0 ≤ m := by by_contra! ht; nlinarith
  have a : rad m * co r ≤ m := by
    apply (sq_le_sq₀ (mul_nonneg (rad_pos _).le hc) hm).mp
    rw [mul_pow,rad_sq]
    have t := pow_le_pow_left₀ hc q 2
    nlinarith [congrArg (fun x => m^2*x) (code r)]
  have b : 1 ≤ rad m * si r := by
    apply (sq_le_sq₀ (by norm_num) (mul_nonneg (rad_pos _).le hs.le)).mp
    rw [mul_pow,rad_sq]
    nlinarith [pow_le_pow_left₀ hc q 2,code r]
  rw [le_div_iff₀ (rad_pos _)]
  linarith [mul_le_mul_of_nonneg_right a hpos]

def Box (l r d e : ℕ) (m C : ℝ) := ct r ≤ m ∧ m ≤ ct l ∧ co e ≤ C ∧ C ≤ co d
def Test (l r d e : ℕ) (v : Space) (s : ℝ) :=
  ‖v‖^2 = 1+s^2 ∧ 0 < s ∧ s ≤ ct l ∧
  ∃ j, (j = d ∨ j = e) ∧ co r*s-si r ≤ co j*v 0-si j*|v 2|
theorem box_test {l r d e : ℕ} (hc : 0 ≤ co r) (hs : 0 < si r)
    {m C S s : ℝ} {v : Space} (p : Params m C S) (b : Box l r d e m C) (h : Blue m C S v s)
    (hpos : 0 < s) : Test l r d e v s := by
  refine ⟨h.1,hpos,h.2.1.trans b.2.1,?_⟩
  have t : co r*s-si r ≤ C*v 0-S*|v 2| := (relax hc hs b.1 hpos.le).trans ((div_le_iff₀ (rad_pos _)).mpr
    (by rw [mul_comm _ (rad m)]; exact h.2.2 hpos))
  rcases endpoint (x := v 0) b.2.2.1 b.2.2.2 p.s (abs_nonneg (v 2)) p.unit (code e) (code d)
    with g | g
  · exact ⟨e,.inr rfl,t.trans g⟩
  exact ⟨d,.inl rfl,t.trans g⟩

def Safe (l r d e : ℕ) (extra : Space → ℝ → Prop) :=
  ∃ P, ValidSites P ∧ (∀ v, Hits P v 0) ∧
    ∀ v s, Test l r d e v s → extra v s → Hits P v s
theorem safe_layout {l r d e : ℕ} {extra : Space → ℝ → Prop}
    {m C S : ℝ} (hc : 0 ≤ co r) (hs : 0 < si r) (p : Params m C S)
    (b : Box l r d e m C) (safe : Safe l r d e extra) : Layout m C S extra := by
  obtain ⟨P,hp,h0,h⟩ := safe
  refine ⟨P,hp,fun v s hv ex => ?_⟩
  rcases lt_or_ge 0 s with pos | neg
  · exact h v s (box_test hc hs p b hv pos) (ex pos)
  obtain ⟨q,hq,hh⟩ := h0 v
  exact ⟨q,hq,neg.trans hh⟩
end
end G

