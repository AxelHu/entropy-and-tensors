import SlidingPencil.Balance

/-! No logarithmic loss in the primary estimate. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

theorem square_root (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hZ : Primary p Z)
    (hz : BoxZero T U V L) {n : ℕ}
    (c : cod p U + cod p V + cod p L ≤ (2:ℝ)^(3*n)) :
    Cover p T (fun _ => True) (432*(cod p U + cod p V + cod p L)*2^n) := by
  obtain ⟨u,hu⟩ := integral_cod hp hX U
  obtain ⟨v,hv⟩ := integral_cod hp hY V
  obtain ⟨l,hl⟩ := integral_cod hp hZ L
  let B := u+v+l
  have he : cod p U + cod p V + cod p L = B := by simp [B,hu,hv,hl]
  rw [he] at c ⊢
  have h : B ≤ 2^(3*n) := by exact_mod_cast c
  have hh : (B:ℝ)^2 < (2:ℝ)^(6*n+1) := by
    have h₁ := pow_le_pow_left₀ (by positivity) c 2
    rw [←pow_mul,show 3*n*2=6*n by omega] at h₁
    rw [pow_succ (2:ℝ) (6*n)]
    linarith [show (0:ℝ) < 2^(6*n) by positivity]
  have a := exchange_low hp hX hY hz he.le hh n
  have b := high_cover hp hX hz he.le hh (2*n) n
  have ab := a.join b (R:=fun t => t < B) (by
    intro t ht
    rw [show 2*n+n=3*n by omega]
    omega) (exchange_cost h)
  obtain ⟨A,D,C,h',e⟩ := ab
  refine ⟨A,D,C,h',?_⟩
  intro t _ x hx y hy z he'
  rcases lt_or_ge t B with ht|ht
  · exact e _ ht _ hx _ hy _ he'
  exact after_budget hp hX hY hZ hz (he.le.trans (by exact_mod_cast ht)) _ _ _

#print axioms square_root
end
end SlidingPencil
