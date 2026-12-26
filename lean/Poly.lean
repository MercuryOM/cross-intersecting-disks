import Core
namespace G.Poly
structure V where
  x : ℤ
  y : ℤ
  z : ℤ

structure Row where
  a : V
  b : ℤ
  c : ℤ

structure Fr where
  n : ℤ
  d : ℤ

def dot (v w : V) := v.x*w.x+v.y*w.y+v.z*w.z
def cross (v w : V) : V :=
  ⟨v.y*w.z-v.z*w.y,v.z*w.x-v.x*w.z,v.x*w.y-v.y*w.x⟩
def comb (p q r : ℤ) (x y z : V) : V :=
  ⟨p*x.x+q*y.x+r*z.x,p*x.y+q*y.y+r*z.y,p*x.z+q*y.z+r*z.z⟩

def bil (a b c : ℤ) (l u : Fr) :=
  a*l.n*u.n + b*(l.n*u.d+l.d*u.n)+c*l.d*u.d

def clip (F H : V) (D : ℤ) (l u : Fr) : List Row → Bool
  | [] =>
    let a := D*D-dot H H
    let b := -dot F H
    let c := D*D-dot F F
    decide (0 < bil a b c l l) && decide (0 < bil a b c l u) && decide (0 < bil a b c u u)
  | row::tail =>
    let g := dot row.a H-D*row.c
    let t := D*row.b-dot row.a F
    if 0 < g then
      if t*l.d < g*l.n then true
      else clip F H D l (if t*u.d < g*u.n then ⟨t,g⟩ else u) tail
    else if g < 0 then
      if g*u.n > t*u.d then true
      else clip F H D (if g*l.n > t*l.d then ⟨-t,-g⟩ else l) u tail
    else decide (t < 0) || clip F H D l u tail

def check3 (rs : List Row) (u : Fr) (a b c : Row) :=
  let x := cross b.a c.a
  let y := cross c.a a.a
  let z := cross a.a b.a
  let d := dot c.a z
  let j := if d < 0 then (-1 : ℤ) else 1
  let F := comb (j*a.b) (j*b.b) (j*c.b) x y z
  let H := comb (j*a.c) (j*b.c) (j*c.c) x y z
  clip F H (j*d) ⟨0,1⟩ u rs

def step (rs : List Row) (v : V) (next : Row → Bool) :=
  rs.any (fun a => decide (0 < dot a.a v)) &&
  rs.any (fun a => decide (dot a.a v < 0)) &&
  rs.all (fun a => decide (dot a.a v = 0) || next a)

def check (rs : List Row) (u : Fr) (p q : V) :=
  step rs (cross p q) fun a =>
  step rs (cross p a.a) fun b =>
  step rs (cross a.a b.a) fun c => check3 rs u a b c
end G.Poly
