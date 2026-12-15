import PolygonStar.ContactChart

/-! Scales of the kernel, masses, and projected coordinates. -/
noncomputable section
namespace PolygonStar.Contact
open Real Finset PlanarStar
open PlanarStar.Panel (Vec)
open Margins (real_sq)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000

def rays (p : Site) (X : ℕ → Poly) (r u : ℝ) :=
  (X 3).real p = r^2*cos u ∧ (X 4).real p = r^2*sin u

lemma rays_dot {p : Site} {u r : ℝ} {x y : Poly} (hq : rays p (lin x y) r u)
    (v : Fin 5 → ℝ) (z : Vec 2) (h₁ : v 3 = z 0) (h₂ : v 4 = z 1) :
    testRow p v (lin x y) = r^2*PlanarStar.dot z u := by
  obtain ⟨ha,hb⟩ := hq
  change x.real p = _ at ha
  change y.real p = _ at hb
  rw [lin_eq,h₁,h₂,ha,hb,dot_eq]; ring

lemma rays_g {p : Site} {u v : ℝ} {x y : ℕ → Poly} {r s l : Poly}
    (hx : rays p x (r.real p) u) (hy : rays p y (s.real p) v)
    (he : l.real p = r.real p*s.real p*chord u v) :
    (g r s l x y).real p = 1320*(r.real p)^2*(s.real p)^2*G u v := by
  simp [g,real_sq,hx.1,hx.2,hy.1,hy.2,he,G,PlanarStar.H,cos_sub]
  ring

def aux (m o : ℝ) := 395/264-2*m/3-7/10*o
def sec (m o : ℝ) := 18/11-m/2-7/10*o
def cost (β γ : ℝ) := masses β γ 1*chord 0 (2*γ)+masses β γ 2*chord 0 (π+2*β)

namespace Setup
variable {p : Site} {β γ : ℝ} (S : Setup p β γ)

lemma ray₀ (p : Site) : rays p X ((1:Poly).real p) 0 := by
  norm_num [rays,X,lin]

include S
lemma ray₁ : rays p Y (r.real p) (2*γ) := by
  norm_num [rays,Y,lin,real_sq,S.bz₁,S.bz₂,cos_two_mul',sin_two_mul]
  constructor <;> ring

lemma ray₂ : rays p Z (s.real p) (π+2*β) := by
  norm_num [rays,Z,lin,real_sq,S.by₁,S.by₂,cos_add,sin_add,cos_two_mul',sin_two_mul]
  constructor <;> ring

lemma kern₁ : a₁.real p = 1320*(r.real p)^2*G 0 (2*γ) := by
  simpa using rays_g (ray₀ p) S.ray₁ (l:=e) (by simpa using S.first)
lemma kern₂ : a₂.real p = 1320*(s.real p)^2*G 0 (π+2*β) := by
  simpa using rays_g (ray₀ p) S.ray₂ (l:=f) (by simpa using S.second)
lemma kern₃ : a₃.real p = 1320*(r.real p)^2*(s.real p)^2*G (2*γ) (π+2*β) :=
  rays_g S.ray₁ S.ray₂ S.third

lemma spent : m.real p = h.real p * cost β γ := by
  have hr := S.rp
  have hs := S.sp
  simp [m,S.weight₁,S.weight₂,S.first,S.second,cost]
  field_simp

lemma first_allowance : A.real p = 13200*h.real p*aux (cost β γ) (masses β γ 0) := by
  simp [A,S.weight₀,S.spent,aux]
  ring
lemma second_allowance : B.real p = 13200*h.real p*sec (cost β γ) (masses β γ 0) := by
  simp [B,S.weight₀,S.spent,sec]
  ring

end Setup
end PolygonStar.Contact
