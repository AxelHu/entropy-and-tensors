import PlanarStar.Chart
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 1050000

@[simp] lemma num1683 (p : Site) : Poly.real p 1683 = 1683 := by
  change ((1683:ℕ):ℝ) = _
  norm_num
@[simp] lemma num1320 (p : Site) : Poly.real p 1320 = 1320 := by
  change ((1320:ℕ):ℝ) = _
  norm_num
@[simp] lemma num1120 (p : Site) : Poly.real p 1120 = 1120 := by
  change ((1120:ℕ):ℝ) = _
  norm_num
@[simp] lemma num2640 (p : Site) : Poly.real p 2640 = 2640 := by
  change ((2640:ℕ):ℝ) = _
  norm_num
@[simp] lemma num395 (p : Site) : Poly.real p 395 = 395 := by
  change ((395:ℕ):ℝ) = _
  norm_num
@[simp] lemma num176 (p : Site) : Poly.real p 176 = 176 := by
  change ((176:ℕ):ℝ) = _
  norm_num
@[simp] lemma num36 (p : Site) : Poly.real p 36 = 36 := by
  change ((36:ℕ):ℝ) = _
  norm_num

namespace Chart
variable {p : Site} {a b c : ℝ} (h : Chart p a b c)
include h

lemma dir (i : Fin 4) (k : Fin 2) :
    (table p).X i k = (table p).r i ^ 2 * (scene a b c).X i k := by
  change (Poly.X i k).real p = _ * ray (2*half a b c i) k
  fin_cases k
  · norm_num [Poly.X,Poly.sq,ray,h.left,h.right,cos_two_mul']
    ring
  · norm_num [Poly.X,ray,h.left,h.right,sin_two_mul]
    ring

lemma length (ht : Inside a b c) (i j : Fin 4) :
    (Poly.L i j).real p = (table p).r i * (table p).r j * chord (angles a b c i) (angles a b c j) := by
  by_cases he : i.val = j.val
  · obtain rfl := Fin.ext he
    simp [Poly.L]
  rw [Poly.L,if_neg he]
  split
  next hh =>
    obtain ⟨hr,hs⟩ := ht.order i j (fun e => he (congrArg _ e)) hh
    rw [chord_comm,chord,angles,angles,
      show (2*half a b c j-2*half a b c i)/2 = half a b c j-half a b c i by ring,
      abs_of_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (by linarith)),sin_sub]
    simp only [Poly.real_mul,Poly.real_sub,num2,h.left,h.right]; ring
  next hh =>
    obtain ⟨hr,hs⟩ := ht.order j i (by omega) (by omega)
    rw [chord,angles,angles,
      show (2*half a b c i-2*half a b c j)/2 = half a b c i-half a b c j by ring,
      abs_of_pos (sin_pos_of_pos_of_lt_pi (sub_pos.mpr hr) (by linarith)),sin_sub]
    simp only [Poly.real_mul,Poly.real_sub,num2,h.left,h.right]; ring

lemma edge (ht : Inside a b c) (i : Fin 3) :
    (table p).e i.succ = (table p).r 0 * (table p).r i.succ * (scene a b c).l i :=
  h.length ht 0 i.succ

lemma kernel (ht : Inside a b c) (i j : Fin 4) :
    (table p).G i j = 1320*(table p).r i^2*(table p).r j^2*(scene a b c).K i j := by
  have dx (u : Fin 4) : (Poly.X u 0).real p = (Poly.r u).real p ^ 2 * cos (angles a b c u) := h.dir u 0
  have dy (u : Fin 4) : (Poly.X u 1).real p = (Poly.r u).real p ^ 2 * sin (angles a b c u) := h.dir u 1
  change (Poly.G i j).real p = _ * G (angles a b c i) (angles a b c j)
  simp only [Poly.G,Poly.sq,Poly.real_add,Poly.real_mul,Poly.real_sub,num1683,num1320,num1120,
    h.length ht,dx,dy,G,H,cos_sub,table]
  ring

lemma offset (ht : Inside a b c) (i : Fin 3) :
    (table p).delta i.succ =
      13200*(table p).r 0 ^ 2*(table p).r i.succ^2*(scene a b c).cross i := by
  have he : (table p).delta i.succ = (table p).G 0 i.succ +
      2640*(table p).r 0*(table p).r i.succ*(table p).e i.succ := by
    simp only [table,Poly.delta,Poly.real_add,Poly.real_mul,num2640]
  rw [he,Scene.cross,h.edge ht]
  have hg : (table p).G 0 i.succ =
      1320*(table p).r 0^2*(table p).r i.succ^2*(scene a b c).K 0 i.succ := h.kernel ht 0 _
  rw [hg]
  ring

end Chart
end PlanarStar
