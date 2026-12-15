import WeakEmbeddings.MeshProbe

/-! Pay a refinement with a tuple of rounded values; no error accumulates across ages. -/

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
variable (s : m.Desk n) {u v : Bits n} {δ : ℝ} {a K R J : ℕ}

def joint (δ : ℝ) (a K d : ℕ) (u : Bits n) :=
  (s.code δ (a+K) u, fun j : Bits d => s.rounded (s.room δ (a+K) u) a K j u)

lemma joint_refines (δ : ℝ) (a : ℕ) (hd : m.Tests d) (hk : m.Accurate K) :
    s.Refines δ (a+2*K) (s.joint δ a K d) := by
  intro u hu v hv h
  obtain ⟨he,hj⟩ := Prod.mk.inj h
  obtain ⟨hr,ht,_⟩ := s.data δ (a+K) u hu v hv he
  refine ⟨hr,ht,(hd _ _ _ ?_).mono (hk.bound a)⟩
  intro j
  have he' : s.rounded (s.room δ (a+K) u) a K j u =
      s.rounded (s.room δ (a+K) v) a K j v := congrFun hj j
  rw [← s.room_eq he] at he'
  exact s.rounded_close _ _ _ _ (in_class hu _) (class_spec.mpr ⟨hv,he.symm⟩) he'

lemma reveal_eq {Ω V W : Type*} [h : DecidableEq V] (S : Finset Ω)
    (f : Ω → W) (g : Ω → V) (x : Ω) :
    reveal S f g x = Real.log #((fibre S f (f x)).image g) := by
  have he : h = Classical.typeDecidableEq V := Subsingleton.elim _ _
  subst h
  rfl

lemma joint_bill (δ : ℝ) (a K d : ℕ) (hu : u ∈ s.U) :
    reveal s.U (s.code δ (a+K)) (s.joint δ a K d) u ≤
      ∑ j : Bits d, s.low (s.room δ (a+K) u) a K j := by
  let I := s.room δ (a+K) u
  let Z (j : Bits d) := s.cloud I a K (s.testPoint I a K j)
  have hi : I.Nonempty := s.room_ne _ _ hu
  have hh : I.image (s.joint δ a K d) ⊆ {s.code δ (a+K) u} ×ˢ Fintype.piFinset Z := by
    apply image_subset_iff.mpr
    intro v hv
    have he : s.code δ (a+K) v = s.code δ (a+K) u := (class_spec.mp hv).2
    refine mem_product.mpr ⟨mem_singleton.mpr he,Fintype.mem_piFinset.mpr ?_⟩
    intro j
    change s.rounded (s.room δ (a+K) v) a K j v ∈ Z j
    rw [s.room_eq he]
    exact s.rounded_mem _ _ _ _ hv
  have hl := Real.log_le_log (real_card_pos (hi.image _)) (Nat.cast_le.mpr (card_le_card hh))
  rw [card_product,card_singleton,one_mul,Fintype.card_piFinset,Nat.cast_prod,Real.log_prod] at hl
  · rw [reveal_eq];exact hl
  exact fun j _ => (real_card_pos (s.cloud_ne _ _ _ hi _)).ne'

def minimum (δ : ℝ) (a K d : ℕ) (u : Bits n) :=
  av univ (fun j : Bits d => s.low (s.room δ (a+K) u) a K j)

lemma joint_av (δ : ℝ) (a : ℕ) (hd : m.Tests d) (hk : m.Accurate K)
    (hn : s.U.Nonempty) :
    s.load δ (a+2*K) - s.load δ (a+K) ≤
      (2:ℝ)^d * av s.U (s.minimum δ a K d) := by
  apply (sub_le_sub (s.load_min _ (s.joint_refines δ a hd hk)) le_rfl).trans
  rw [load]
  apply (entropy_diff_le_reveal hn _ _).trans
  rw [← av_mul]
  apply av_le
  intro u hu
  apply (s.joint_bill δ a K d hu).trans
  rw [minimum,av,bits_card,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]

end Desk
end World
end WeakEmbeddings
