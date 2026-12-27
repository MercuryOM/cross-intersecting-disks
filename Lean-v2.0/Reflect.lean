import Trial
namespace G
noncomputable section
def flip (e f : ℝ) (x : Space) := vec (x 0) (e*x 1) (f*x 2)
theorem flip_dot (e f : ℝ) (x y : Space) :
    inner ℝ (flip e f x) y = inner ℝ x (flip e f y) := by
  simp [inner3,flip,vec]; ring
theorem flip_norm {e f : ℝ} (he : e^2=1) (hf : f^2=1) (x : Space) : ‖flip e f x‖=‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm3,flip,vec,mul_pow,he,hf]

def Red (X : Space) := X ∈ segment ℝ redL.pt redP.pt ∨ X ∈ segment ℝ redH.pt redQ.pt ∨
  X ∈ segment ℝ redP.pt redQ.pt
def Fold (X : Space) := ∃ e f : ℝ, e^2=1 ∧ f^2=1 ∧ Red (flip e f X)
theorem foldLine {X Y Z : Space} (h : X ∈ segment ℝ Y Z) (e f : ℝ)
    (he : e^2=1) (hf : f^2=1) (g : ∀ T ∈ segment ℝ (flip e f Y) (flip e f Z), Red T) : Fold X := by
  obtain ⟨a,b,ha,hb,d,rfl⟩ := h
  refine ⟨e,f,he,hf,g _ ⟨a,b,ha,hb,d,?_⟩⟩
  ext i; fin_cases i <;> simp [flip,vec] <;> ring
abbrev TV := liftQ trialV
set_option maxHeartbeats 2000000
theorem folded {X : Space} (h : Edge TV X) : Fold X := by
  have HQ : redH.pt ∈ segment ℝ (TV 0) (TV 1) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i; fin_cases i <;> norm_num [TV,liftQ,trialV,Q.pt,vec,redH]
  have LP : redL.pt ∈ segment ℝ (TV 2) (TV 3) := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    ext i; fin_cases i <;> norm_num [TV,liftQ,trialV,Q.pt,vec,redL]
  have cross (i j : I) (e f : ℝ) (he : e^2=1) (hf : f^2=1)
      (a : flip e f (TV i) = redQ.pt) (b : flip e f (TV j) = redP.pt)
      (g : X ∈ segment ℝ (TV i) (TV j)) : Fold X := by
    apply foldLine g e f he hf
    rw [a,b,segment_symm]
    exact fun _ z => .inr (.inr z)
  obtain ⟨i,j,ij,g⟩ := h
  have cases' : (i=0 ∧ j=1) ∨ (i=0 ∧ j=2) ∨ (i=0 ∧ j=3) ∨
      (i=1 ∧ j=2) ∨ (i=1 ∧ j=3) ∨ (i=2 ∧ j=3) := by
    clear g; revert ij; revert j; revert i; decide
  rcases cases' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rcases cutSeg HQ g with a|a
    · rw [segment_symm] at a
      apply foldLine a 1 (-1) (by norm_num) (by norm_num)
      have u : flip 1 (-1) redH.pt = redH.pt := by ext k; fin_cases k <;> norm_num [flip,Q.pt,vec,redH]
      have v : flip 1 (-1) (TV 0) = redQ.pt := by ext k; fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redQ]
      rw [u,v]; exact fun _ z => .inr (.inl z)
    apply foldLine a 1 1 (by norm_num) (by norm_num)
    simp only [show ∀ t, flip 1 1 t=t by intro t; ext k; fin_cases k <;> simp [flip,vec]]
    exact fun _ z => .inr (.inl z)
  · refine cross 0 2 (-1) (-1) (by norm_num) (by norm_num) ?_ ?_ g <;>
      ext k <;> fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redQ,redP]
  · refine cross 0 3 1 (-1) (by norm_num) (by norm_num) ?_ ?_ g <;>
      ext k <;> fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redQ,redP]
  · refine cross 1 2 (-1) 1 (by norm_num) (by norm_num) ?_ ?_ g <;>
      ext k <;> fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redQ,redP]
  · refine cross 1 3 1 1 (by norm_num) (by norm_num) ?_ ?_ g <;>
      ext k <;> fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redQ,redP]
  rcases cutSeg LP g with a|a
  · rw [segment_symm] at a
    apply foldLine a (-1) 1 (by norm_num) (by norm_num)
    have u : flip (-1) 1 redL.pt = redL.pt := by ext k; fin_cases k <;> norm_num [flip,Q.pt,vec,redL]
    have v : flip (-1) 1 (TV 2) = redP.pt := by ext k; fin_cases k <;> norm_num [flip,Q.pt,vec,TV,liftQ,trialV,redP]
    rw [u,v]; exact fun _ z => .inl z
  apply foldLine a 1 1 (by norm_num) (by norm_num)
  simp only [show ∀ t, flip 1 1 t=t by intro t; ext k; fin_cases k <;> simp [flip,vec]]
  exact fun _ z => .inl z
end
end G
