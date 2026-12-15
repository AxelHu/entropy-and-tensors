import FixedSlices.Read

/-! Projected cost bounds without any uniform convergence assumption. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Block
variable (D : SIFS A E) (V : Submodule ℝ E) (p : Block A B)

lemma multi_lower (h : D.Stable V) (n : ℕ) :
    n * (p.read D V - D.toll) ≤ (p.multi n).read D V := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact read_nn _ _ _
  | succ n ih =>
    have he := (p.multi n).read_plus D V (p.multi 1) h
    rw [p.read_step,←p.read_power] at he
    push_cast
    linarith

lemma rate_lower (hp : p.RealCode) (h : D.Stable V) (hs : (p.sys D hp).Stable V) :
    p.read D V - D.toll ≤ ((p.sys D hp).down V hs).s := by
  apply ge_of_tendsto ((p.sys D hp).proj_limit V hs)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm,←p.read_multi D V hp]
  exact p.multi_lower D V h n

lemma rate_zero (hp : p.RealCode) : p.read D ⊥ - D.toll ≤ (p.sys D hp).s := by
  have he := p.rate_lower D ⊥ hp D.stable_bot (p.sys D hp).stable_bot
  have hv := (p.sys D hp).down_tight ⊥ (p.sys D hp).stable_bot (p.sys D hp).bot_saturated
  simpa only [finrank_bot,Nat.cast_zero,zero_mul,add_zero] using he.trans_eq
    (show _ = (p.sys D hp).s by simpa using hv.symm)

lemma repeated_lower (h : D.Stable V) (m n : ℕ) :
    n * ((p.multi m).read D V - D.toll) ≤ (p.multi (m*n)).read D V := by
  induction n with
  | zero => rw [Nat.cast_zero,zero_mul]; exact read_nn _ _ _
  | succ n ih =>
    rw [Nat.mul_succ,p.read_power]
    have he := (p.multi (m*n)).read_plus D V (p.multi m) h
    push_cast
    linarith only [he,ih]

lemma divisible_lower (h : D.Stable V) {m n : ℕ} (hm : 0 < m) (hd : m ∣ n) :
    n * (((p.multi m).read D V - D.toll) / m) ≤ (p.multi n).read D V := by
  obtain ⟨r,rfl⟩ := hd
  rw [Nat.cast_mul,mul_comm (m:ℝ),mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr hm).ne']
  exact p.repeated_lower D V h m r

end Block
end FixedSlices
