import WeakEmbeddings.Observation

/-! Actual signal sets in terminal coordinates. An output rotation does not affect separation. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace World
variable {m : World E F A} {n W T B i j k d l H : ℕ} {θ ρ : ℝ}

namespace Book
variable (e : m.Book θ T B) (a : Page B T)
variable {R K z J t : ℕ} {δ : ℝ}

open AdditiveGrowth
open AffineEmbeddings.Model (Turns unwind)

def display (l i n t : ℕ) (y : F) :=
  unwind (e.flow a l (i+n) t)
    (y - ev (e.state a l (i+n)) (view m a i n (t-(i+n))))

def offer (l H n i t : ℕ) (δ : ℝ) (K : ℕ) :=
  (e.fund a l H n i δ K (t-(i+n))).image (e.display a l i n t)

lemma display_dist (l i n t : ℕ) (x y : F) :
    dist (e.display a l i n t x) (e.display a l i n t y) =
      (e.flow a l (i+n) t).r⁻¹ * dist x y := by
  rw [display,display,unwind,unwind,dist_smul₀,Real.norm_of_nonneg
    (inv_pos.mpr (e.flow a l (i+n) t).pos).le,(e.flow a l (i+n) t).U.symm.isometry.dist_eq,
    dist_sub_right]

lemma display_inj (l i n t : ℕ) : Function.Injective (e.display a l i n t) := by
  intro x y he
  by_contra hn
  have hx := e.display_dist a l i n t x y
  rw [he,dist_self] at hx
  exact (mul_pos (inv_pos.mpr (e.flow a l (i+n) t).pos) (dist_pos.mpr hn)).ne hx

lemma offer_ne (h : e.Uses a l H W n i) (t : ℕ) (δ : ℝ) (K : ℕ) :
    (e.offer a l H n i t δ K).Nonempty := (e.fund_ne a h δ K _).image _

lemma offer_payment (h : e.Uses a l H W n i) (t : ℕ) (δ : ℝ) (K : ℕ) :
    Real.log #(e.offer a l H n i t δ K) = e.amount a l H W n i δ K (t-(i+n)) := by
  rw [offer,amount,if_pos h,card_image_of_injective _ (e.display_inj _ _ _ _ _)]

lemma offer_sep (h : e.Uses a l H W n i) (ht : i+n ≤ t) (hT : t ≤ T) (δ : ℝ) (K : ℕ) :
    separated (e.offer a l H n i t δ K) (m.step K) := by
  intro x hx y hy hxy
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
  have hl := h.1.1.1
  have hs : separated (e.fund a l H n i δ K (t-(i+n))) (m.gauge (t-(i+n)) K) :=
    (mesh_spec _ (m.gauge_pos _ _).le).2.1
  rw [e.display_dist,le_inv_mul_iff₀ (e.flow a l (i+n) t).pos]
  exact (mul_le_mul_of_nonneg_right
    (e.flow_bounds a (by omega : l ≤ i+n) ht hT).2 (m.step_pos _).le).trans
      (hs x hx' y hy' (fun hh => hxy (congrArg _ hh)))

def Change (l i n t K : ℕ) (δ : ℝ) (x : F) :=
  ∃ u : List Bool, ∃ v : Sim F, u.length = n ∧
    v.r = (e.flow a l i (i+n)).r ∧ Turns v (e.flow a l i (i+n)) δ ∧
    m.Protects l v (push (word m.φ u) v (e.state a l i)) ∧
    m.Near (push (word m.φ u) v (e.state a l i)) (e.state a l (i+n))
      (m.α^(t-(i+n)+K)) ∧
    unwind (e.flow a l (i+n) t)
      (delta (push (word m.φ u) v (e.state a l i)) (e.state a l (i+n))
        (view m a i n (t-(i+n)))) = x

lemma offer_change (h : e.Uses a l H W n i) (hi : i+n ≤ T)
    (hδ : 0 < δ) {x : F} (hx : x ∈ e.offer a l H n i t δ K) :
    e.Change a l i n t K δ x := by
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  let s := e.desk a l i H n
  let u := block a.2 i n
  let q := t-(i+n)+K
  have hh : x ∈ (s.room δ q u).image (s.value (view m a i n (t-(i+n)))) :=
    (mesh_spec _ (m.gauge_pos (t-(i+n)) K).le).1 hx'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hh
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.room_info hδ h.2 hv
  have hs : s.Valid θ l := e.valid_desk a h.1.1.2.2.1 h.1.1.1 hi
  have he : s.emit u = e.flow a l i (i+n) := e.actual a h.1.1.2.2.1 h.1.1.1 hi h.2
  have he' : s.update u = e.state a l (i+n) := by
    rw [Desk.update,he];exact e.start_end a _ _ _
  rw [he] at h₂ h₃
  rw [he'] at h₄
  exact ⟨List.ofFn v,s.emit v,List.length_ofFn,h₂,h₃,hs.guard v h₁,h₄,rfl⟩

end Book
end World
end WeakEmbeddings
