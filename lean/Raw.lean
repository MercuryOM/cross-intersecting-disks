import Poly
namespace G.Poly
structure Ray where
  v : V
  t : ℤ
  w : ℤ
structure Four where
  a : Ray
  b : Ray
  c : Ray
  d : Ray
def Ray.row (a : Ray) : Row := ⟨a.v,0,a.t⟩
def Ray.ok (a : Ray) := 0 < dot a.v a.v ∧ 0 ≤ a.t ∧ dot a.v a.v ≤ a.t^2 ∧ 0 < a.w
instance (a : Ray) : Decidable a.ok := by unfold Ray.ok; infer_instance
def Four.ok (p : Four) := p.a.ok ∧ p.b.ok ∧ p.c.ok ∧ p.d.ok ∧
  p.a.w*p.a.v.x+p.b.w*p.b.v.x+p.c.w*p.c.v.x+p.d.w*p.d.v.x=0 ∧
  p.a.w*p.a.v.y+p.b.w*p.b.v.y+p.c.w*p.c.v.y+p.d.w*p.d.v.y=0 ∧
  p.a.w*p.a.v.z+p.b.w*p.b.v.z+p.c.w*p.c.v.z+p.d.w*p.d.v.z=0
instance (p : Four) : Decidable p.ok := by unfold Four.ok; infer_instance
def Four.rows (p : Four) := [p.a.row,p.b.row,p.c.row,p.d.row]
def ca (i : ℕ) : ℤ := 100000000-(i:ℤ)^2
def sa (i : ℕ) : ℤ := 20000*i
def da (i : ℕ) : ℤ := 100000000+(i:ℤ)^2
def cap (r j : ℕ) (i : ℤ) : Row :=
  ⟨⟨-ca j * da r,0,i*sa j*da r⟩,sa r*da j,-ca r*da j⟩
def sys (p : Four) (l r j : ℕ) (extra : List Row) :=
  check (p.rows ++ cap r j (-1) :: cap r j 1 :: extra) ⟨ca l,sa l⟩ p.a.v p.b.v
def both (p : Four) (l r d e : ℕ) (extra : List Row) :=
  sys p l r d extra && sys p l r e extra
def scale : ℤ := 6*1024^2*1000000
def negX (q : Bool) (a b : ℕ) : V :=
  let i := (a : ℤ)
  let j := (b : ℤ)
  ⟨-10*(2*i-1024)*1024*1000000, -15*i*(if q then j else 1024)*1000000,
   -15*(1024-i)*(if q then 1024 else j)*1000000⟩
def edge (q : Bool) (a b : ℕ) (t : ℤ) : Row := ⟨negX q a b,t,-scale⟩
def cornerOK (p : Four) (q : Bool) (l r d e a b : ℕ) (t : ℤ) :=
  decide (0 ≤ t ∧ dot (negX q a b) (negX q a b) - scale^2 ≤ t^2) &&
  both p l r d e [edge q a b t]

def verifyD (l r d e : ℕ) (p : Four) :=
  decide (0 < l ∧ p.ok) && both p l r d e []
def verifyF (q : Bool) (l r d e a b c f : ℕ) (p : Four) (x y z w : ℤ) :=
  decide (0 < l ∧ p.ok) && cornerOK p q l r d e a c x &&
  cornerOK p q l r d e a f y && cornerOK p q l r d e b c z && cornerOK p q l r d e b f w
end G.Poly
