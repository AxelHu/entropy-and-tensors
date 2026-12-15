import WeakEmbeddings.Codes
import AffineEmbeddings.Multiplicity

/-! Fine entropy pays a uniform linear amount, up to an endpoint cost. -/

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


open AdditiveGrowth
namespace Desk
variable {s : m.Desk n} {δ c : ℝ} {q t e : ℕ}

lemma Valid.contact (hs : s.Valid θ l) {u : Bits n} (hu : u ∈ s.U) {y : F} (hy : y ∈ m.Y) :
    ∃ x ∈ m.X, dist (ev s.f ((word m.φ (List.ofFn u)).act x)) ((s.emit u).act y) ≤
      m.level (θ*m.α^l) s.ρ n * m.D := by
  obtain ⟨x,hx,he⟩ := hs.hit u hu
  have hd := m.dy _ he _ hy
  refine ⟨x,hx,?_⟩
  have hh := mul_le_mul (hs.cut u hu).upper hd dist_nonneg (hs.band.lev_pos n).le
  rw [← Sim.dist_act,update,ev_push,Sim.act_back] at hh
  exact hh

lemma size_room [Fintype A] (hs : s.Valid θ l) (hb : m.Branch d c) (hc : 0 < c)
    (ht : m.α^t*m.D ≤ c*(θ*m.α^l)) (hn : n = d*e+t)
    (h : s.f ∉ m.bad l n q) (δ : ℝ) (u : Bits n) (hu : u ∈ s.U) :
    #(s.room δ q u) ≤ (2^d-1)^e*2^t := by
  obtain ⟨y,hy⟩ := m.dst.ne
  refine hb.count hc hs.band.pos hs.bounds ((s.emit u).act y) e hn
    (R:=m.level (θ*m.α^l) s.ρ n * m.D) ?_ _ ?_
  · rw [level,div_mul_eq_mul_div,div_le_iff₀ hs.band.positive,congrArg (fun j => m.α^j) hn,pow_add]
    exact (show s.ρ*(m.α^(d*e)*m.α^t)*m.D = (s.ρ*m.α^(d*e))*(m.α^t*m.D) by ring).le.trans
      ((mul_le_mul_of_nonneg_left ht (mul_pos hs.band.pos (m.apow _)).le).trans_eq (by ring))
  intro v hv
  obtain ⟨hv,he⟩ := class_spec.mp hv
  obtain ⟨hr,_,hd⟩ := s.data δ q v hv u hu he
  rw [← hs.separates h hv hu hr hd]
  exact hs.contact hv hy

lemma income [Fintype A] (hs : s.Valid θ l) (hm : s.many)
    (hb : m.Branch d c) (hd : 0 < d) (hc : 0 < c) (ht : m.α^t*m.D ≤ c*(θ*m.α^l))
    (hn : n = d*e+t) (h : s.f ∉ m.bad l n q) (δ : ℝ) :
    (d:ℝ)*e*Model.info d - Real.log 2 ≤ s.load δ q := by
  apply le_trans _ (entropy_lower hm.ne (f:=s.code δ q) (size_room hs hb hc ht hn h δ))
  have hm' : (2:ℝ)^n ≤ 2*#s.U := by exact_mod_cast (show (2:ℕ)^n ≤ 2*#s.U from hm)
  have hz : d ≠ 0 := hd.ne'
  have hp : (0:ℝ) < (2^d-1:ℕ) := by
    have he := one_lt_pow₀ (by decide : (1:ℕ) < 2) hz
    exact_mod_cast (show 0 < 2^d-1 by omega)
  have he' := Real.log_le_log (by positivity) hm'
  rw [Real.log_mul (by norm_num) (real_card_pos hm.ne).ne',Real.log_pow,congrArg (fun j : ℕ => (j:ℝ)) hn] at he'
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul
    (by positivity) (by positivity),Real.log_pow,Real.log_pow,Model.info]
  push_cast at he'
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hz
  rw [mul_comm (d:ℝ),mul_assoc,mul_div_cancel₀ _ hd']
  linarith only [he']

end Desk
end World
end WeakEmbeddings
