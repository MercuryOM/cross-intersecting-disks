import Core
namespace G.Lower
noncomputable section
structure ID where
  x : ℤ
  y : ℤ
  r : ℤ

def ID.toD (d : ID) : Disk := ⟨d.x,d.y,abs (d.r : ℝ), abs_nonneg _⟩
def dd (a b : ID) := (a.x-b.x)^2 + (a.y-b.y)^2
def ok (a b : ID) := 0 < a.r ∧ 0 < b.r ∧ dd a b ≤ (a.r+b.r)^2
def cert (a b c : ID) (i j k : ℤ) :=
  0 < i ∧ 0 < j ∧ 0 < k ∧
  (i+j+k)*(i*a.r^2+j*b.r^2+k*c.r^2) <
  i*j*dd a b+i*k*dd a c+j*k*dd b c
instance (a b : ID) : Decidable (ok a b) := by unfold ok; infer_instance
instance (a b c : ID) (i j k : ℤ) : Decidable (cert a b c i j k) := by unfold cert; infer_instance

theorem meet (a b : ID) (h : ok a b) : (a.toD.body ∩ b.toD.body).Nonempty := by
  unfold ok dd at h
  rcases h with ⟨ha,hb,h⟩
  have A : 0 < (a.r : ℝ) := by exact_mod_cast ha
  have B : 0 < (b.r : ℝ) := by exact_mod_cast hb
  have C : ((a.x : ℝ)-b.x)^2 + ((a.y : ℝ)-b.y)^2 ≤ ((a.r : ℝ)+b.r)^2 := by exact_mod_cast h
  refine ⟨pt ((b.r*a.x+a.r*b.x : ℝ)/(a.r+b.r)) ((b.r*a.y+a.r*b.y : ℝ)/(a.r+b.r)), ?_, ?_⟩
  all_goals
    rw [mem]
    simp [pt, ID.toD]
    field_simp
    first | nlinarith only [mul_le_mul_of_nonneg_left C (sq_nonneg (a.r : ℝ))]
          | nlinarith only [mul_le_mul_of_nonneg_left C (sq_nonneg (b.r : ℝ))]

set_option maxHeartbeats 2000000 in
theorem forbid (a b c : ID) (i j k : ℤ) (h : cert a b c i j k)
    (p : Plane) (A : p ∈ a.toD.body) (B : p ∈ b.toD.body) (C : p ∈ c.toD.body) : False := by
  unfold cert dd at h
  rcases h with ⟨hi,hj,hk,h⟩
  have I : 0 < (i : ℝ) := by exact_mod_cast hi
  have J : 0 < (j : ℝ) := by exact_mod_cast hj
  have K : 0 < (k : ℝ) := by exact_mod_cast hk
  have E : ((i:ℝ)+j+k)*(i*(a.r:ℝ)^2+j*(b.r:ℝ)^2+k*(c.r:ℝ)^2) <
      (i:ℝ)*j*(((a.x:ℝ)-b.x)^2+((a.y:ℝ)-b.y)^2) +
      (i:ℝ)*k*(((a.x:ℝ)-c.x)^2+((a.y:ℝ)-c.y)^2) +
      (j:ℝ)*k*(((b.x:ℝ)-c.x)^2+((b.y:ℝ)-c.y)^2) := by exact_mod_cast h
  simp only [mem, ID.toD, sq_abs] at A B C
  have L := add_le_add (add_le_add (mul_le_mul_of_nonneg_left A I.le)
    (mul_le_mul_of_nonneg_left B J.le)) (mul_le_mul_of_nonneg_left C K.le)
  have M := mul_le_mul_of_nonneg_left L (show 0 ≤ (i:ℝ)+j+k by positivity)
  linarith only [E,M,
    sq_nonneg ((i:ℝ)*(p 0-a.x)+j*(p 0-b.x)+k*(p 0-c.x)),
    sq_nonneg ((i:ℝ)*(p 1-a.y)+j*(p 1-b.y)+k*(p 1-c.y))]

theorem pad {s : Finset Plane} (h : s.card ≤ 3) :
    ∃ x y z : Plane, ∀ p ∈ s, p = x ∨ p = y ∨ p = z := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨0,0,0,by simp⟩
  rcases (s.erase x).eq_empty_or_nonempty with e | ⟨y,hy⟩
  · refine ⟨x,x,x,fun p hp => Or.inl ?_⟩
    by_contra hn
    have hp' := Finset.mem_erase.mpr ⟨hn,hp⟩
    simp [e] at hp'
  rcases ((s.erase x).erase y).eq_empty_or_nonempty with e | ⟨z,hz⟩
  · refine ⟨x,y,y,fun p hp => ?_⟩
    by_contra! hn
    have hp' := Finset.mem_erase.mpr ⟨hn.2.1, Finset.mem_erase.mpr ⟨hn.1,hp⟩⟩
    simp [e] at hp'
  refine ⟨x,y,z,fun p hp => ?_⟩
  have hc : ((s.erase x).erase y).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
    omega
  by_cases a : p = x
  · exact .inl a
  by_cases b : p = y
  · exact .inr (.inl b)
  exact .inr (.inr (Finset.card_le_one.mp hc _ (Finset.mem_erase.mpr
    ⟨b,Finset.mem_erase.mpr ⟨a,hp⟩⟩) _ hz))
end
end G.Lower

