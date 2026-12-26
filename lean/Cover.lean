import Endpoint
namespace G
noncomputable section
abbrev Goal := ℝ → ℝ → ℝ → ℝ → Prop
def Tile (G : Goal) (l r d e a b c f : ℕ) :=
  ∀ m C u w, Box l r d e m C → unit a ≤ u → u ≤ unit b → unit c ≤ w → w ≤ unit f → G m C u w
variable {g : Goal} {l r d e a b c f : ℕ}
theorem cutA (k : ℕ) (x : Tile g l k d e a b c f) (y : Tile g k r d e a b c f) :
    Tile g l r d e a b c f := by
  rintro m C u w ⟨h1,h2,h3⟩
  rcases le_total (ct k) m with h | h
  · exact x _ _ _ _ ⟨h,h2,h3⟩
  exact y _ _ _ _ ⟨h1,h,h3⟩
theorem cutD (k : ℕ) (x : Tile g l r d k a b c f) (y : Tile g l r k e a b c f) :
    Tile g l r d e a b c f := by
  rintro m C u w ⟨h1,h2,h3,h4⟩
  rcases le_total (co k) C with h | h
  · exact x _ _ _ _ ⟨h1,h2,h,h4⟩
  exact y _ _ _ _ ⟨h1,h2,h3,h⟩
theorem cutU (k : ℕ) (x : Tile g l r d e a k c f) (y : Tile g l r d e k b c f) :
    Tile g l r d e a b c f := by
  intro m C u w h l' r'
  rcases le_total u (unit k) with t | t
  · exact x _ _ _ _ h l' t
  exact y _ _ _ _ h t r'
theorem cutW (k : ℕ) (x : Tile g l r d e a b c k) (y : Tile g l r d e a b k f) :
    Tile g l r d e a b c f := by
  intro m C u w h l' r' j z
  rcases le_total w (unit k) with t | t
  · exact x _ _ _ _ h l' r' j t
  exact y _ _ _ _ h l' r' t z

def DGoal : Goal := fun m C _ _ => ∀ S, Params m C S → Direct m C S
def FGoal (q : Bool) : Goal := fun m C u w => ∀ S, Params m C S →
  1+m^2 < m^2*‖face q u w‖^2 → Layout m C S (fun v s => s ≤ score (anchor q) v (face q u w))
def DSafe (l r d e : ℕ) := Safe l r d e (fun _ _ => True)
def FSafe (q : Bool) (l r d e a b c f : ℕ) :=
  Safe l r d e (fun v s => ∃ i j, Ends (unit a) (unit b) i ∧ Ends (unit c) (unit f) j ∧
    s ≤ score (anchor q) v (face q i j))

theorem code_pos (r : ℕ) (hr : 0 < r ∧ r ≤ 10000) : 0 ≤ co r ∧ 0 < si r := by
  have hu : (r:ℝ) ≤ 10000 := by exact_mod_cast hr.2
  have hp : (0:ℝ) < r := by exact_mod_cast hr.1
  unfold co si
  exact ⟨div_nonneg (by nlinarith) (by positivity),by positivity⟩
theorem directLeaf (hr : 0 < r ∧ r ≤ 10000) (h : DSafe l r d e) :
    Tile DGoal l r d e a b c f := by
  intro m C u w hbox _ _ _ _ S p
  exact safe_layout (code_pos r hr).1 (code_pos r hr).2 p hbox h
theorem faceLeaf {q : Bool} (hr : 0 < r ∧ r ≤ 10000) (h : FSafe q l r d e a b c f) :
    Tile (FGoal q) l r d e a b c f := by
  intro m C u w hbox hl hu hj hw S p _
  obtain ⟨P,hp,hc⟩ := safe_layout (code_pos r hr).1 (code_pos r hr).2 p hbox h
  refine ⟨P,hp,fun v s hb he => hc _ _ hb (fun pos => ?_)⟩
  obtain ⟨i,j,hi,hj',bound⟩ := corners (scoreCorner (anchor q) v) q hl hu hj hw
  exact ⟨i,j,hi,hj',(he pos).trans bound⟩

def Short (q : Bool) (l a c : ℕ) :=
  ct l ^2 * ‖face q (unit a) (unit c)‖^2 ≤ 1+ct l ^2

theorem excluded {q : Bool} (h1 : Short q l a c) (h2 : Short q l a f)
    (h3 : Short q l b c) (h4 : Short q l b f) : Tile (FGoal q) l r d e a b c f := by
  intro m C u w box hl hu hj hw S p large
  exfalso
  obtain ⟨i,j,hi,hj',bound⟩ := corners normCorner q hl hu hj hw
  have t : ct l ^2 * ‖face q i j‖^2 ≤ 1+ct l ^2 := by
    rcases hi with rfl | rfl <;> rcases hj' with rfl | rfl <;> assumption
  have le : m^2 ≤ ct l ^2 := pow_le_pow_left₀ p.pos.le box.2.1 _
  have g : 1 < ‖face q u w‖^2 := by
    by_contra! z
    nlinarith [mul_le_mul_of_nonneg_left z (sq_nonneg m)]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) bound 2) (sq_nonneg (ct l)),
    mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr g.le)]

def Rect (l r d e : ℕ) := Tile DGoal l r d e 0 1024 0 1024
def Band (l r d e : ℕ) := ∀ q, Tile (FGoal q) l r d e 0 1024 0 1024

theorem rect {m C S : ℝ} (h : Rect l r d e) (p : Params m C S) (box : Box l r d e m C) :
    Switch m C S :=
  directSwitch (h m C 0 0 box (by norm_num [unit]) (by norm_num [unit])
    (by norm_num [unit]) (by norm_num [unit]) S p)
theorem band {m C S : ℝ} (h : Band l r d e) (p : Params m C S) (box : Box l r d e m C) :
    Switch m C S := by
  apply transferSwitch
  intro q u w a' b' c' f'
  exact h q m C u w box (by simpa [unit] using a') (by norm_num [unit];assumption)
    (by simpa [unit] using c') (by norm_num [unit];assumption) S p
end
end G
