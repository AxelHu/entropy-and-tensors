import AffineEmbeddings.Sweep
import AffineEmbeddings.Guard

/-! A block and its guard can be replaced by fresh bits without changing the experiment. -/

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

def packet (p : m.Palette δ) (s : m.State) (ω : Bits T) (i n a K : ℕ) :=
  noise p (atDay s ω i) (block ω i n) a K (frag ω (i+n) a)

def amount (p : m.Palette δ) (s : m.State) (ω : Bits T) (i n a K : ℕ) :=
  Real.log #(packet p s ω i n a K)

lemma old_volume (p : m.Palette δ) (s : m.State) (ω : Bits T) (u : Bits n) (j : Bits d)
    (hd : d ≤ a) (ht : i+n+a ≤ T) :
    amount p s (edit (edit ω i u) (i+n) j) i n a K =
    volume p (atDay s ω i) u a K (List.ofFn j ++ frag ω (i+n+d) (a-d)) := by
  have hf : frag (edit (edit ω i u) (i+n) j) (i+n) a =
      List.ofFn j ++ frag ω (i+n+d) (a-d) := by
    rw [← Nat.add_sub_of_le hd,frag_cat,frag_edit _ _ (by omega),
      frag_away _ j (Or.inr le_rfl),frag_away _ u (Or.inr (by omega)),Nat.add_sub_of_le hd]
  have hb : block (edit (edit ω i u) (i+n) j) i n = u := by
    apply List.ofFn_injective
    exact (frag_away _ j (Or.inl le_rfl)).trans (frag_edit _ u (by omega))
  have hs : atDay s (edit (edit ω i u) (i+n) j) i = atDay s ω i := by
    rw [atDay,frag_away _ j (Or.inl (by omega)),frag_away _ u (Or.inl (by omega))]
    rfl
  rw [amount,packet,hf,hb,hs]
  rfl

lemma age (p : m.Palette δ) (s : m.State) (hd : m.Tests d) (hK : 0 < K)
    (hda : d ≤ a) (ht : i+n+a ≤ T) :
    av (univ : Finset (Bits T)) (fun ω =>
      load p (atDay s ω i) n (a+2*K) - load p (atDay s ω i) n (a+K)) ≤
    (2:ℝ)^d * av (univ : Finset (Bits T)) (fun ω => amount p s ω i n a K) := by
  let f := fun ω : Bits T => amount p s ω i n a K
  rw [resample (show i+n+d ≤ T by omega) f,
    resample (show i+n ≤ T by omega) (fun ω =>
      av (univ : Finset (Bits d)) (fun j => f (edit ω (i+n) j))),← av_mul]
  apply av_le
  intro ω _
  have hl : d + (frag ω (i+n+d) (a-d)).length = a := by simp [Nat.add_sub_of_le hda]
  exact (guard_av p _ n hd hK _ hl).trans_eq
    (congrArg ((2:ℝ)^d * ·) (av_congr (fun u _ =>
      av_congr (fun j _ => (old_volume p s ω u j hda ht).symm))))

lemma ages (p : m.Palette δ) (s : m.State) (hd : m.Tests d) (hK : 0 < K)
    (hdr : d ≤ R) (ht : i+n+(R+J) ≤ T) :
    av (univ : Finset (Bits T)) (fun ω => ∑ k ∈ range K,
      (load p (atDay s ω i) n (R+(J+k)+K) - load p (atDay s ω i) n (R+k+K))) ≤
    (2:ℝ)^d * av (univ : Finset (Bits T)) (fun ω =>
      ∑ j ∈ range J, amount p s ω i n (R+j) K) := by
  have he (ω : Bits T) :
      ∑ k ∈ range K,
      (load p (atDay s ω i) n (R+(J+k)+K) - load p (atDay s ω i) n (R+k+K)) =
      ∑ j ∈ range J,
      (load p (atDay s ω i) n (R+j+2*K) - load p (atDay s ω i) n (R+j+K)) := by
    apply (telescope (fun x => load p (atDay s ω i) n (R+x+K)) J K).symm.trans
    exact sum_congr rfl fun j _ => by rw [show R+(j+K)+K = R+j+2*K by omega]
  simp_rw [he]
  rw [av_sum,av_sum,mul_sum]
  exact sum_le_sum fun j hj => age p s hd hK (by omega)
    (by have := mem_range.mp hj;omega)

end Model
end AffineEmbeddings
