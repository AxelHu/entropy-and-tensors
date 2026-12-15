import WeakEmbeddings.Contacts
import AffineEmbeddings.Pulse

/-! Two-sided test at a fixed centre, with its frequency charged to a bounded monotone profile. -/

noncomputable section
namespace WeakEmbeddings
open Finset
open scoped Classical

open AffineEmbeddings

variable {F A Ω : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : A → Sim F} {Y : Set F} {s : ℕ → ℝ} {y : Ω → F}
    {T i j k : ℕ} {f : Ω → ℕ → Sim F} {a : Ω} {x : F} {r : ℝ}

structure Guards (Y : Set F) (y : Ω → F) (f : Ω → ℕ → Sim F) (i j : ℕ)
    (p q : Sim F) (x : F) (r : ℝ) : Prop where
  keeps : ∀ z, p.back z ∈ Y → dist z x ≤ r → q.back z ∈ Y
  codes : ∀ a, f a i = p → dist (y a) x ≤ r → f a j = q

lemma Guards.later (h : Guards Y y f i j (f a i) (f a j) x r)
    (hf : Reads ψ Y s y T f) (hy : Attr ψ Y) (hik : i ≤ k) (hk : k ≤ T) :
    Guards Y y f k j (f a k) (f a j) x r :=
  ⟨fun z hz => h.keeps z (hf.up hy hik hk hz),
   fun b hb => h.codes b (hf.earlier b a i k hik hk hb)⟩

def profile (Y : Set F) (y : Ω → F) (f : Ω → ℕ → Sim F) (a : Ω) (i : ℕ)
    (x : F) (r : ℝ) (d : ℕ) : ℝ :=
  #((contacts Y y f a i x r).filter fun j => i ≤ j+d)

lemma profile_bound [Fintype A] (h : Reads ψ Y s y T f) (hy : Attr ψ Y)
    (dec : Antitone s) (hi : i ≤ T) (hs : 0 < s i) (a : Ω)
    {C : ℝ} {M : ℕ} (hc : ClusterAt ψ Y C M) (d : ℕ) :
    profile Y y f a i x (C*s i) d ≤ 2*(M:ℝ) := by
  unfold profile
  exact_mod_cast (card_filter_le _ _).trans (h.card_contacts (x:=x) hy dec hi hs a hc)

lemma visible (B : Finset ℕ) {H m : ℕ} (hm : m ≤ H)
    (hx : #((B.filter fun j => i ≤ j+H)) < #((B.filter fun j => i ≤ j+m))+1) :
    ∀ j, i-H ≤ j → j < i-m → j ∉ B := by
  intro j hj hj' h
  have he : B.filter (fun j => i ≤ j+m) ⊂ B.filter (fun j => i ≤ j+H) := by
    refine ⟨fun k hk => mem_filter.mpr ⟨(mem_filter.mp hk).1,by
      have := (mem_filter.mp hk).2; omega⟩,?_⟩
    intro hs
    have hh := (mem_filter.mp (hs (mem_filter.mpr ⟨h,by omega⟩))).2
    omega
  exact (card_lt_card he).not_ge (Nat.le_of_lt_succ hx)

lemma profile_guard {H m : ℕ} {z : F} {d : ℝ} (hm : m ≤ H)
    (hz : r + dist z x ≤ d)
    (hx : profile Y y f a i x d H < profile Y y f a i x d m + 1) :
    Guards Y y f (i-H) (i-m) (f a (i-H)) (f a (i-m)) z r := by
  have h := visible (i:=i) (contacts Y y f a i x d) hm (by
    unfold profile at hx
    exact_mod_cast hx)
  have avoid (k : ℕ) (hk : i-H ≤ k) (hk' : k < i-m) :
      ¬(Escapes Y f a k (k+1) x d ∨ Rival y f a k (k+1) x d) :=
    fun q => h k hk hk' (mem_filter.mpr ⟨mem_range.mpr (by omega),q⟩)
  have hle (w : F) (hw : dist w z ≤ r) : dist w x ≤ d :=
    (dist_triangle _ _ _).trans ((add_le_add_left hw _).trans hz)
  constructor
  · intro w hw hd
    have hkeeps (k : ℕ) (hk : i-H ≤ k) (hk' : k ≤ i-m) : (f a k).back w ∈ Y := by
      induction k, hk using Nat.le_induction with
      | base => exact hw
      | succ k hk ih =>
        by_contra hn
        exact avoid k hk hk' (.inl ⟨w,ih (by omega),hn,hle w hd⟩)
    exact hkeeps _ (by omega) le_rfl
  intro b hb hd
  have hcodes (k : ℕ) (hk : i-H ≤ k) (hk' : k ≤ i-m) : f b k = f a k := by
    induction k, hk using Nat.le_induction with
    | base => exact hb
    | succ k hk ih =>
      by_contra hn
      exact avoid k hk hk' (.inr ⟨b,ih (by omega),hn,hle _ hd⟩)
  exact hcodes _ (by omega) le_rfl

lemma profile_mono (Y : Set F) (y : Ω → F) (f : Ω → ℕ → Sim F) (a : Ω) (i : ℕ)
    (x : F) (r : ℝ) : Monotone (profile Y y f a i x r) := by
  intro m H h
  exact Nat.cast_le.mpr (card_le_card (fun j hj =>
    mem_filter.mpr ⟨(mem_filter.mp hj).1,by have := (mem_filter.mp hj).2; omega⟩))

end WeakEmbeddings
