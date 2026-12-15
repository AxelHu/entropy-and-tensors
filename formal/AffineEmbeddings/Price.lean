import AffineEmbeddings.Transfer

/-! Use the simultaneous additive growth theorem to bound the total income on small schedules. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

open AdditiveGrowth

namespace Model
variable {m : Model E F A} {P : Finset m.State} {s : m.State} {T t n : ℕ}

variable {δ : ℝ} {p : m.Palette δ} {u v : Bits n} {q : ℕ}
variable {d K i a R J M U : ℕ}
variable {L W : ℕ} {ε : ℝ} {I : Finset ℕ}
variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
open scoped Pointwise
variable {ω : Bits T}

lemma Plan.near_sum (h : m.Plan K L R W δ ε) (p : m.Palette δ)
    (ht : W+t ≤ T) (hP : m.Pool T P) (hs : s ∈ P)
    (hi : Schedule n R t I) (hc : #I ≤ L) :
    Approximates (atDay s ω t) (4*K) (basis P ω s t (4*K) + ∑ i ∈ I, offer p s ω t n K i) := by
  intro z hz
  obtain ⟨b,hb,x,hx,rfl⟩ := mem_add.mp hz
  obtain ⟨r,hr,he,rfl⟩ := basis_rep hb
  have hw : W+(frag ω 0 t).length ≤ T := by rwa [frag_length]
  obtain ⟨f,hf,hd⟩ := h.reuse hw he (hP.tube _ hr _ hs) (h.realize hi hc hx) hc
  have hn := h.endgap
  have ho := hP.small (n:=4*K) hr hs he (by omega)
  refine ⟨f,hf.trans (State.common_size (hP.same _ hr _ hs) he),
    ((osc_of_close hd).add ho).mono (by linarith only [m.unit_pos (4*K)]),?_⟩
  have hx' := hd m.z m.hz
  rw [dist_eq_norm,delta] at hx'
  rw [dist_comm,dist_eq_norm,← sub_sub]
  exact hx'.trans (by linarith only [m.unit_pos (4*K)])

def Price (m : Model E F A) (b C : ℝ) : Prop :=
  ∀ {K L R W : ℕ} {δ ε : ℝ}, m.Plan K L R W δ ε → ∀ p : m.Palette δ,
    ∀ {T t n : ℕ} {P : Finset m.State} {s : m.State} (ω : Bits T) {I : Finset ℕ},
    W+t ≤ T → m.Pool T P → s ∈ P → Schedule n R t I → #I ≤ L →
    Real.log #(basis P ω s t (4*K)) + b * dues p s ω t n K I ≤ m.capacity (4*K) + C

lemma pricing [Fintype A] (m : Model E F A) :
    ∃ b > (0:ℝ), ∃ C : ℝ, m.Price b C := by
  obtain ⟨a,ha⟩ := exists_nat_gt (2*(m.D/m.g)+1)
  obtain ⟨b,hb,C,hc⟩ := uniform_many (E:=F) a (show (0:ℝ)<1/4 by norm_num)
  refine ⟨b,hb,C,?_⟩
  intro K L R W δ ε h p T t n P s ω I ht hP hs hi hn
  obtain ⟨hY,U,hu,hc'⟩ := (h.near_sum (ω:=ω) p ht hP hs hi hn).cover
    ((basis_ne hs ω t _).add (offer_sum_ne _ _ _ _ _ _ _))
  have hfee := hc I (offer p s ω t n K) (basis P ω s t (4*K)) U m.Y _ (signal_pos m K)
    (basis_ne hs ω t _) (fun _ _ => noise_ne _ _ _ _ _ _) (basis_sep _ _ _ _ _)
    (fun _ _ => noise_sep _ _ _ _ _ _) (m.chains.avoids ha.le) hY hu
  exact hfee.trans (add_le_add hc' le_rfl)

end Model
end AffineEmbeddings
