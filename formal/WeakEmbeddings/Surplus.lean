import WeakEmbeddings.Ledger
import WeakEmbeddings.Balance
import WeakEmbeddings.Selection

/-! Fix all geometric scales first. Then the posterior loss can be made small at this whole fixed horizon. -/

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


lemma surplus (hnr : m.NoReturn)
    (hC : 0 ≤ C) (hb : 0 < b) (hp : m.Price b C)
    (h' : m.Plan l K L R P δ ε) (hg : m.margin l ≤ 1)
    (hr : l ≤ R) (hd : d ≤ R) (hdk : m.Tests d)
    (hM : ClusterAt m.ψ m.Y m.width M) (hpM : 0 < M)
    (hη : 0 < η) (hl : η ≤ 1/100) (he : 10*m.burden*η ≤ m.bump b d)
    (hk : 0 < K) (hK : m.Accurate K) (hfee : terminalFee C M ≤ m.bump b d*K)
    (hx : 0 ≤ r) (hy : m.CanSample θ r η l)
    (hc : m.Capped (θ*m.α^l) (4*K) P (r+m.bump b d))
    (hL : m.Enough (r+m.bump b d) b C K L)
    (hn : R < n) (hjump : ∀ J, m.Jump θ δ l n R J K) : False := by
  have hi := m.bump_pos hb d
  obtain ⟨J,A₀,hA⟩ := m.bad_rare l hnr (show 0 < n by omega) (1/8) (by norm_num)
  let Z := n+R+J
  let W := Z+P+4*K
  have hw : n+R+J+P ≤ W := Nat.le_add_right _ _
  have hW : 4*K ≤ W := Nat.le_add_left _ _
  obtain ⟨ε',hep,he₁,he₂⟩ := credits hη Z
  obtain ⟨H,hH,hs⟩ := hy W (Z+l) ε' hep
  obtain ⟨N,hN⟩ := exists_nat_gt
    (max (4*((l:ℝ)+A₀+(Z+W:ℕ)))
      ((4*m.overhead l W K + 5*m.burden*l)/m.bump b d))
  obtain ⟨T,hT,B,e,ht,hb₁,hb₂⟩ := hs (N+Z+W)
  let V := T-W
  let U := V-Z
  have hV : V+W = T := by unfold V;omega
  have hu : U+n+R+J ≤ V := by unfold U Z at *;omega
  have hU : U+(Z+W) = T := by unfold U;omega
  have htv : V ≤ T := by omega
  have hpt : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hNt : (N:ℝ) < T := by exact_mod_cast (show N < T by omega)
  obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp (hN.trans hNt)
  have ha := hA J le_rfl e l H W (by omega)
  have hprofit := profitable hpt.le (show (U:ℝ)+(Z+W:ℕ) = T by exact_mod_cast hU)
    hl hb₁ (hb₂.trans (mul_le_mul_of_nonneg_right he₁ hpt.le)) ha ht₁.le
  have hnw := e.ledger (add_nonneg hx hi.le) hC hb hp hc hL h' hg hr hH hw hn
    (hjump _) hdk hK hd hW hV hu hpM hM hprofit
  have hf : e.fog l H W Z V ≤ (l:ℝ)+2*η*T := by
    apply (e.fog_le (by unfold V;omega : V ≤ T-W) l H Z).trans
    have hf₁ := mul_le_mul_of_nonneg_left hb₂
      (show 0 ≤ (Z:ℝ)+1 by positivity)
    linarith only [hb₁,hf₁,mul_le_mul_of_nonneg_right he₂ hpt.le]
  exact balance (by exact_mod_cast hk : (1:ℝ) ≤ K) hpt
    (Nat.cast_le.mpr htv) ht hx hi m.burden_nn (terminalFee_nn hC M)
    (Nat.cast_nonneg _) hη.le he hfee (by rw [mul_comm (m.bump b d)]; exact (div_lt_iff₀ hi).mp ht₂) hf hnw

end World
end WeakEmbeddings
