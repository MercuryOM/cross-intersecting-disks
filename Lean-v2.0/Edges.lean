import PairTest
namespace G
inductive Cert where
  | small
  | extra
  | pair (d : Box)
  | cut (w : Q) (a b : ℤ) (left right : Cert)
def verify (lo hi : ℤ) (u v x y : Q) : Cert → Bool
  | .small => short hi x && short hi y
  | .extra => chordOK x y && chordOK u v && thirdOK x u && thirdOK x v &&
      thirdOK y u && thirdOK y v
  | .pair d => chordOK x y && d.ok && d.limit lo x y u v && d.test x && d.test y
  | .cut w a b l r => onLine x y w a b && verify lo hi u v x w l && verify lo hi u v w y r

abbrev FourQ := I → Q
def checks (P V : FourQ) : Prop :=
  ∀ i, 0 < (P i).d ∧ 0 < (V i).d ∧ dot (P i) (P i) = (P i).d^2 ∧
    dot (V i) (P i) < 0 ∧ ∀ j, i = j ∨ dot (V i) (P j) = (V i).d*(P j).d
instance (P V : FourQ) : Decidable (checks P V) := by unfold checks; infer_instance

noncomputable section
def liftQ (P : FourQ) : Quad := fun i => (P i).pt
theorem polar_ok {P V : FourQ} (h : checks P V) : Polar (liftQ P) (liftQ V) := by
  constructor
  · intro i
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [liftQ,qnorm (h i).1,(h i).2.2.1,Int.cast_pow,div_self (by have := dpos (h i).1; positivity)]
    norm_num
  · intro i
    simp only [liftQ,qdot (h i).2.1 (h i).1]
    exact div_neg_of_neg_of_pos (by exact_mod_cast (h i).2.2.2.1)
      (mul_pos (dpos (h i).2.1) (dpos (h i).1))
  intro i j ne
  unfold liftQ
  rw [qdot (h i).2.1 (h j).1,((h i).2.2.2.2 j).resolve_left ne,Int.cast_mul,
    div_self (mul_pos (dpos (h i).2.1) (dpos (h j).1)).ne']

def Exclude (A B C S : ℝ) (R X : Space) :=
  1 < B^2*‖X‖^2 → 1 ≤ inner ℝ X R+tau X*tau R → PairFail A B C S X
def Wins (A B C S : ℝ) (R : Space) :=
  ∃ P V, Polar P V ∧ ∀ X, Edge V X → Exclude A B C S R X
def Row (lo hi : ℤ) (u v : Q) :=
  ∀ A B C S, Band A B C S → val lo ≤ B → B ≤ val hi →
    ∀ R, R ∈ segment ℝ u.pt v.pt → 1 < B^2*‖R‖^2 → Wins A B C S R
def Safe (lo hi : ℤ) (u v x y : Q) :=
  ∀ A B C S, Band A B C S → val lo ≤ B → B ≤ val hi →
    ∀ R, R ∈ segment ℝ u.pt v.pt → 1 < B^2*‖R‖^2 →
      ∀ X, X ∈ segment ℝ x.pt y.pt → Exclude A B C S R X

variable {lo hi : ℤ} {u v x y : Q}
theorem qcut {a b : ℤ} {w : Q} (h : onLine x y w a b) : w.pt ∈ segment ℝ x.pt y.pt := by
  obtain ⟨l,r,e⟩ := onLine_ok h
  rw [segment_eq_image]
  exact ⟨_,⟨l,r⟩,e⟩
theorem ends {x y : Q} (h : chordOK x y) : 0 < x.d ∧ 0 < y.d := by
  obtain ⟨u,v,_⟩ := of_decide_eq_true h
  exact ⟨u,v⟩

theorem verify_ok (t : Cert) (pass : verify lo hi u v x y t) : Safe lo hi u v x y := by
  induction t generalizing x y with
  | small =>
    simp only [verify,Bool.and_eq_true] at pass
    intro A B C S h _ hb R _ _ X sx nx
    exact ((short_ok sx pass.1 pass.2 h.b.le nx).not_ge hb).elim
  | extra =>
    simp only [verify,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨⟨p,q⟩,a⟩,b⟩,c⟩,d⟩ := pass
    obtain ⟨px,py⟩ := ends p
    obtain ⟨pu,pv⟩ := ends q
    intro A B C S _ _ _ R sr _ X sx _ meet
    exact ((thirdCut sx sr (chord_ok p) (chord_ok q) (third_ok px pu a) (third_ok px pv b)
      (third_ok py pu c) (third_ok py pv d)).not_ge meet).elim
  | pair d =>
    simp only [verify,Bool.and_eq_true] at pass
    obtain ⟨⟨⟨⟨k,f⟩,l⟩,a⟩,b⟩ := pass
    intro A B C S h hb _ R sr nr X sx nx _
    exact pair_ok h f (bound_ok h hb sx sr nx nr l) sx k a b
  | cut w a b _ _ il ir =>
    simp only [verify,Bool.and_eq_true] at pass
    intro A B C S h hb hc R sr nr X sx
    rcases cutSeg (qcut pass.1.1) sx with j|j
    · exact il pass.1.2 A B C S h hb hc R sr nr X j
    exact ir pass.2 A B C S h hb hc R sr nr X j

theorem six {P V : FourQ} (h : checks P V)
    (ab : Safe lo hi u v (V 0) (V 1)) (ac : Safe lo hi u v (V 0) (V 2))
    (ad : Safe lo hi u v (V 0) (V 3)) (bc : Safe lo hi u v (V 1) (V 2))
    (bd : Safe lo hi u v (V 1) (V 3)) (cd : Safe lo hi u v (V 2) (V 3)) :
    Row lo hi u v := by
  have all (i j : I) (g : i < j) : Safe lo hi u v (V i) (V j) := by
    fin_cases i <;> fin_cases j <;> (first | exact ab | exact ac | exact ad | exact bc | exact bd | exact cd | (exfalso; revert g; decide))
  intro A B C S p l r R sr nr
  refine ⟨_,_,polar_ok h,?_⟩
  rintro X ⟨i,j,g,sx⟩
  exact all i j g A B C S p l r R sr nr X sx

theorem rowB (k : ℤ) (l : Row lo k u v) (r : Row k hi u v) : Row lo hi u v := by
  intro A B C S p a b
  rcases le_total B (val k) with e|e
  · exact l A B C S p a e
  exact r A B C S p e b
theorem rowR (w : Q) (a b : ℤ) (k : onLine u v w a b)
    (l : Row lo hi u w) (r : Row lo hi w v) : Row lo hi u v := by
  intro A B C S p i j R g
  exact (cutSeg (qcut k) g).elim (l A B C S p i j R) (r A B C S p i j R)
theorem narrow {i j : ℤ} (h : Row i j u v) (a : i ≤ lo) (b : hi ≤ j) : Row lo hi u v :=
  fun A B C S p l r => h A B C S p ((val_mono a).trans l) (r.trans (val_mono b))
#print axioms verify_ok
end
end G
