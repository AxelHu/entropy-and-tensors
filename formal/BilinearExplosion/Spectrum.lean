import BilinearMoments.Profile

noncomputable section
namespace BilinearExplosion.Peak

variable {l β d g h x y s F b k K u v z φ a A C ν H R : ℝ}

def base (l β d : ℝ) := β*d-(l+1-β)*d^2

def best (l β : ℝ) := β^2/(4*(l+1-β))

def centre (l β : ℝ) := β/(2*(l+1-β))

def cost (l g : ℝ) := (l-3/2)*(l-1)*g^2/l

def cap (l d g : ℝ) := ((l+1)*d^2+(l-1)*g^2)/(2*l)

def scalarTerm (l d k : ℝ) :=
  if k ≤ 2 then k*(1+d-(l+1)/2)+(l-3)*k^2/8
  else k*(1+d-k/2)-(l+1)/2

def dualTerm (l d K : ℝ) := K*(1-d)/2+K^2*(l-3)/(8*(l+1))

/-- Large-multiplicity profile data after discarding the nonpositive
filtration cases. x and y are the upper and lower slopes. -/
structure Shape (l β d s g h x y : ℝ) : Prop where
  width : l = 3 ∨ l = 4 ∨ 5 ≤ l
  parity : β = 1/2 ∨ β = 1
  nonneg : 0 ≤ d
  mass : s = l-d
  enough : β ≤ s
  mult : h = 1 ∨ h = l-1
  total : s = h*x+(l-h)*y
  lower : 0 ≤ y
  upper : x ≤ 1
  gap : g = x-y
  order : 0 ≤ g
  split : g = 0 ∨ (β = 1 ∧
    (h = 1 → 1 ≤ 4*l*(1-x)*(x-(l-1)*g)) ∧
    (h = l-1 → 1 ≤ 4*l*y*(1-y-(l-1)*g)))

/-- The two witness bounds, with u,v the truncated rank sums on
the high and low slope classes. -/
structure Witnesses (l β d s g h x y F b k K u v φ : ℝ) : Prop where
  F0 : 0 ≤ F
  k0 : 0 ≤ k
  K0 : 0 ≤ K
  K1 : K ≤ l+1
  F1 : F ≤ cap l d g
  scalar : 2*F ≤ (d+1-y)*k
  u0 : 0 ≤ u
  v0 : 0 ≤ v
  u1 : u ≤ h*x
  v1 : v ≤ (l-h)*y
  rank : u+v ≤ K
  joint : 2*b ≤ x*u + y*v
  primal : φ ≤ base l β d + (2*l-2*β-1)*F + scalarTerm l d k
  dual : φ ≤ -s*(s-β) + (2*l-2*β-1)*b + dualTerm l d K

lemma sharp_base (hl : 2 ≤ l) (he : β ≤ 1) : base l β d ≤ best l β := by
  have ha : 0 < 4*(l+1-β) := by linarith
  unfold base best
  rw [le_div_iff₀ ha]
  nlinarith only [sq_nonneg (2*(l+1-β)*d-β)]

lemma sharp_centre (hl : 2 ≤ l) (he : β ≤ 1)
    (hp : best l β ≤ base l β d) : d = centre l β := by
  have ha : 0 < 4*(l+1-β) := by linarith
  unfold base best at hp
  rw [div_le_iff₀ ha] at hp
  unfold centre
  rw [eq_div_iff (by linarith : 2*(l+1-β) ≠ 0)]
  apply sub_eq_zero.mp
  apply sq_eq_zero_iff.mp
  nlinarith only [hp,sq_nonneg (d*(2*(l+1-β))-β)]

end BilinearExplosion.Peak
end
