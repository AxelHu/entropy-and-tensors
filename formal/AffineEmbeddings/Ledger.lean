import AffineEmbeddings.Ceiling

/-! Simultaneous accounting for a full history and all resampling windows. -/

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
variable {b C : ℝ}

lemma Price.statement (hp : m.Price b C) (hb : 0 < b)
    (h : m.Plan K L R W δ ε) (hL : m.capacity (4*K)+C < b*L*Real.log 2)
    (p : m.Palette δ) (ω : Bits T) (hT : T = W+U) (hP : m.Pool T P)
    (hne : P.Nonempty) (hn : R < n) (ht : 2*n*M+(R+J) ≤ U) :
    (∑ t ∈ range U, av P (fun s => Real.log #(basis P ω s t (4*K)))) +
      b * av P (fun s => collected p s ω n K R J M) ≤ U * (m.capacity (4*K) + C) := by
  have hday (t : ℕ) (hm : t ∈ range U) :
      av P (fun s => Real.log #(basis P ω s t (4*K))) +
      b * av P (fun s => dues p s ω t n K (eligible n R J M t)) ≤ m.capacity (4*K) + C := by
    rw [← av_mul,← av_add]
    exact av_bound hne (fun _ hs => hp.pay hb h hL p ω
      (by have := mem_range.mp hm;omega) hP hs (eligible_schedule hn.le _ _ _))
  have ht' := sum_le_sum hday
  rw [sum_add_distrib,← mul_sum,← av_sum P (range U) (fun s t => dues p s ω t n K (eligible n R J M t)),sum_const,card_range,nsmul_eq_mul] at ht'
  simpa only [collected_eq p _ ω K (Nat.zero_le R |>.trans_lt hn) ht] using ht'

variable [Fintype A]

lemma Price.total (hp : m.Price b C) (hb : 0 < b)
    (h : m.Plan K L R W δ ε) (hL : m.capacity (4*K)+C < b*L*Real.log 2)
    (p : m.Palette δ) (s : m.State) (hnr : m.NoReturn) (hd : m.Tests d) (hr : d ≤ R)
    (hK : 0 < K) :
    ∃ n : ℕ, 0 < n ∧ ∃ J : ℕ, ∃ A : ℝ, ∀ M U : ℕ, 2*n*M+(R+J) ≤ U →
      (↑(4*K):ℝ) * m.capacity (W+U) + b * m.income d * K * n * M ≤
        U * (m.capacity (4*K)+C) + A := by
  obtain ⟨n,hn,J,D,hcost⟩ := slide p hd hK hnr hr
  obtain ⟨B,hB⟩ := sweeping m (4*K) W h.endgap
  refine ⟨n,by omega,J,B+b*D,?_⟩
  intro M U ht
  obtain ⟨P,hP,hne,he⟩ := m.peak s (W+U)
  have hu (ω : Bits (W+U)) :
      (↑(4*K):ℝ) * m.capacity (W+U) - B +
        b * av P (fun x => collected p x ω n K R J M) ≤ U * (m.capacity (4*K)+C) := by
    rw [← he]
    exact (add_le_add (hB _ U ω _ hP hne rfl) le_rfl).trans
      (hp.statement hb h hL p ω rfl hP hne hn ht)
  have ha := av_bound univ_nonempty (fun ω _ => hu ω)
  rw [av_add,av_const univ_nonempty,av_mul,av_swap] at ha
  have hlo := le_av hne (fun x _ => hcost M (W+U) (by omega) x)
  linarith only [ha,mul_le_mul_of_nonneg_left hlo hb.le]

lemma Price.recur (hp : m.Price b C) (hb : 0 < b)
    (s : m.State) (hnr : m.NoReturn) (hd : m.Tests d) :
    ∃ k : ℕ, ∀ K ≥ k, ∃ n : ℕ, 0 < n ∧ ∃ u : ℕ, ∃ D : ℝ, ∀ M : ℕ,
      (↑(4*K):ℝ)*m.capacity (4*(n*M+u)) + b*m.income d*K*(n*M+u:ℕ) ≤
        (↑(4*(n*M+u)):ℝ) * (m.capacity (4*K)+C) + D := by
  obtain ⟨l,hl,hcap⟩ := cap_ceiling s hb C
  obtain ⟨k,hg⟩ := safe_scales m l
  refine ⟨k+1,?_⟩
  intro K hh
  have hK : 0 < K := by omega
  obtain ⟨R,hr,W,δ,ε,h⟩ := plan m K (l*K) d (by positivity) (hg K (by omega))
  obtain ⟨p⟩ := m.palette h.angle
  obtain ⟨n,hn,J,B,hB⟩ := hp.total hb h (hcap K hK) p s hnr hd hr hK
  let u := W+(R+J)
  refine ⟨n,hn,u,B+b*m.income d*K*u-W*(m.capacity (4*K)+C),?_⟩
  intro M
  have hu := hB M (4*(n*M)+3*W+4*(R+J))
    (by rw [mul_assoc]; omega)
  rw [show W+(4*(n*M)+3*W+4*(R+J)) = 4*(n*M+u) by unfold u; omega] at hu
  push_cast at hu ⊢
  unfold u at *
  push_cast at hu ⊢
  linarith only [hu]

end Model
end AffineEmbeddings
