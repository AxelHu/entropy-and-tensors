import SimilarityDimension.Packets

/-! Turning uniform packet tests into tests under conditional resampling. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

variable {D V} (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

open SimilarityOverlap
variable {s p g j l : ℕ} {t τ : ℝ} (P : (atlas L h).Route s p)

lemma on_board {x y : W A n} (e : P.key (2*j) x = P.key (2*j) y) :
    D.NextTo (s+j) x y := by
  rw [P.even] at e
  exact cell_bounds L h (P.cell j) e

lemma on_deck {x y : W A n} (hl : Even l)
    (e : P.key (2*j+l) x = P.key (2*j+l) y) : D.NextTo (s+j+l/2) x y := by
  rw [show 2*j+l = 2*(j+l/2) by obtain ⟨q,rfl⟩ := hl;omega] at e
  rw [add_assoc]
  exact on_board L h P e

theorem campaign (hl : Even l) (hd : D.Detects V g m n (s+j) l t τ)
    (x : W A n × W A g × W A m) :
    (P.tree (D.source g m) (D.source_pos g m)).ListTests (D.lens t) (P.close τ (2*j) l) τ
      (2*j) l x := by
  letI : DecidableEq (W A n) := Classical.typeDecidableEq _
  let i := 2*j
  let K := P.key (i+l)
  letI : Nonempty (W A n) := ⟨x.1⟩
  let a := Function.invFun K
  intro B hB hs
  have hf (y) : K (a (K y)) = K y := Function.invFun_eq ⟨y,rfl⟩
  have hb (q) (hq : q ∈ B) : P.key i (a q) = P.key i x.1 := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hs hq)
    exact (P.refines i (i+l) (Nat.le_add_right _ _) _ _ (hf y.1)).trans (mem_cell (key:=fun y : W A n × W A g × W A m => P.key i y.1) |>.mp <| hy)
  let C := B.image a
  have hc : (C.card:ℝ) ≤ Real.exp (16*τ*l) := (Nat.cast_le.mpr card_image_le).trans hB
  have hp (q) (hq : q ∈ B) : ∀ y ∈ C, D.NextTo (s+j) (a q) y := by
    intro y hy
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hy
    exact on_board L h P ((hb q hq).trans (hb r hr).symm)
  choose! test ht hu using fun q hq => hd (a q) C hc (hp q hq)
  have hr (y : W A n) (u : W A n) (he : K u = K y) : D.NextTo (s+j+l/2) (a (K y)) u :=
    on_deck L h P hl ((hf y).trans he.symm)
  refine ⟨test,?_,?_⟩
  · intro y hy
    rw [P.fresh_chance]
    rw [←mean_const (post (atlas L h).μ (P.key (2*j+l)) y.1) (1/2)]
    refine mean_le _ fun u hh => ht (K y.1) hy u (hr _ _ ?_)
    exact ((post_pos _ _ ((atlas L h).pos y.1)).mp hh).2
  · intro y z hy hz he hn
    have hx : D.Apart V (s+j) l τ (a (K y.1)) (a (K z.1)) := by
      refine ⟨y.1,z.1,hr _ _ rfl,hr _ _ rfl,?_⟩
      by_contra! hw
      refine hn ⟨he,?_⟩
      rw [show 2*j/2=j by omega]
      exact hw
    rw [P.fresh_chance]
    rw [←mean_const (post (atlas L h).μ (P.key (2*j+l)) z.1) (Real.exp _)]
    refine mean_le _ fun u hh => hu (K y.1) hy (a (K z.1)) (mem_image_of_mem _ hz) hx u
      (hr _ _ ?_)
    exact ((post_pos _ _ ((atlas L h).pos z.1)).mp hh).2


end SIFS

end SimilarityDimension
