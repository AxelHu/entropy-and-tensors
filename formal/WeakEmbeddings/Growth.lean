import WeakEmbeddings.Surplus
import WeakEmbeddings.PlanExists

/-! A fixed increment in rate is independent of the lag, even though every threshold is allowed to depend on it. -/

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

variable {K L R P c t s j' : ℕ} {δ ε : ℝ}

open AdditiveGrowth
open scoped Pointwise
variable {h b C : ℝ} {S : Finset F} {I : Finset ℕ} {X : Set F}

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [Fintype A]
variable {η r : ℝ} {M J : ℕ}


lemma select_error (m : World E F A) (hb : 0 < b) (d : ℕ) :
    ∃ η > (0:ℝ), η ≤ 1/100 ∧ 10*m.burden*η ≤ m.bump b d := by
  let z := m.bump b d
  have hz : 0 < z := m.bump_pos hb d
  have hc := m.burden_nn
  have hp : 0 < 10*m.burden+1 := by positivity
  let η := min (1/100) (z/(10*m.burden+1))
  have he : 0 < η := lt_min (by norm_num) (div_pos hz hp)
  refine ⟨η,he,min_le_left _ _,?_⟩
  have ha : η*(10*m.burden+1) ≤ z :=
    (le_div_iff₀ hp).mp (min_le_right _ _)
  change 10*m.burden*η ≤ z
  linarith only [ha,he]

lemma improve (hnr : m.NoReturn) (hC : 0 ≤ C) (hb : 0 < b)
    (hp : m.Price b C) (hdk : m.Tests d)
    (h₀ : 0 ≤ r) (ht : 0 < θ) (hG : m.Growth θ r) :
    ∃ θ' > (0:ℝ), m.Growth θ' (r+m.bump b d) := by
  obtain ⟨M,hM,hc⟩ := m.clusters.bound _ m.width_pos
  obtain ⟨η,hη,hl,he⟩ := m.select_error hb d
  obtain ⟨l₀,hl₀⟩ := m.shrink zero_lt_one (2*m.D/m.b)
  obtain ⟨l,hl',hys⟩ := hG.select hη l₀
  have hg : m.margin l ≤ 1 := by
    apply le_trans _ (hl₀ l hl')
    rw [margin]
    exact le_of_eq (by ring)
  refine ⟨θ*m.α^l,mul_pos ht (m.apow _),?_⟩
  have hh := m.bump_pos hb d
  obtain ⟨u,hu,he'⟩ := m.enough (add_nonneg h₀ hh.le) hb hC
  obtain ⟨k₁,h₁⟩ := m.swings l u
  obtain ⟨k₂,h₂⟩ := m.shrink m.bp 8
  obtain ⟨k₃,h₃⟩ := exists_nat_gt (terminalFee C M/m.bump b d)
  intro r₀
  let K := r₀+k₁+k₂+k₃+1
  have hk : 0 < K := by unfold K;omega
  have hK : m.Accurate K := by
    rw [Accurate,mul_comm]
    exact h₂ (2*K) (by unfold K;omega)
  have hfee : terminalFee C M ≤ m.bump b d*K := by
    rw [mul_comm]
    exact (div_le_iff₀ hh).mp
      (h₃.le.trans (Nat.cast_le.mpr (by unfold K;omega : k₃ ≤ K)))
  refine ⟨4*K,by unfold K;omega,?_⟩
  by_contra hn
  obtain ⟨S,hS⟩ := cap_of_failure hn
  obtain ⟨R,hR,P,hP,δ,ε,h⟩ := plan (Nat.mul_pos hu hk)
    (h₁ K (by unfold K;omega)) (l+d) S
  obtain ⟨n,hn',hj⟩ := m.choose_jump ht l R K h.angle
  exact surplus hnr hC hb hp h hg (by omega) (by omega) hdk hc hM hη hl he
    hk hK hfee h₀ hys (hS.mono hP) (he' K hk) hn' hj

lemma no_growth (hnr : m.NoReturn) (ht : 0 < θ) (hG : m.Growth θ 0) : False := by
  obtain ⟨b,hb,C,hC,hp⟩ := pricing m
  obtain ⟨d,hd⟩ := m.has_test
  have h₀ := m.bump_pos hb d
  have ha (n : ℕ) : ∃ θ' > (0:ℝ), m.Growth θ' (n*m.bump b d) := by
    induction n with
    | zero => exact ⟨θ,ht,by simpa using hG⟩
    | succ n ih =>
      obtain ⟨t,h₁,h₂⟩ := ih
      rw [Nat.cast_succ,add_one_mul]
      exact improve hnr hC hb hp hd (by positivity) h₁ h₂
  obtain ⟨n,hn⟩ := exists_nat_gt (2*m.allowance/m.bump b d)
  obtain ⟨_,_,hh⟩ := ha n
  exact ((div_lt_iff₀ h₀).mp hn).not_ge hh.limit

end World
end WeakEmbeddings
