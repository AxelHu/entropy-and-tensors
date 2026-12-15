import AffineEmbeddings.Marks

/-! Group all bounded returns by the two intervening words. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : Type*}

namespace Model
variable {m : Model E F A} {n : ℕ} {K : ℕ → Set (Emb E F)}

def returnEvent (m : Model E F A) (K : ℕ → Set (Emb E F))
    (u : Bits n) (a : List Bool) (v : List A) (j : ℕ) :=
  K j ∩ m.through (List.ofFn u ++ a) v ⁻¹' K j

lemma rare_if_lifts [Fintype A] (u : Bits n)
    (h : ∀ a v, m.Rare n (m.returnEvent K u a v)) : m.Rare n K := by
  apply rare_if_returns u
  intro L
  let I := short Bool (2*n*L) ×ˢ short A (m.delay*(2*n*L))
  let D (p : List Bool × List A) := m.returnEvent K u p.1 p.2
  refine ⟨_,finite_rare I D (fun i _ => h i.1 i.2),?_⟩
  intro j s T N hT ω k hv
  obtain ⟨⟨hk,he⟩,l,_,hkl,hl,hl',_⟩ := hv
  let t := 2*n*k
  let d := 2*n*l - t
  let w := frag ω t d
  let e := atDay s ω t
  have h₁ : n ≤ d := by
    have hh := Nat.mul_le_mul_left (2*n) hkl
    rw [Nat.mul_succ] at hh
    unfold d t
    omega
  have h₂ : d ≤ 2*n*L := by
    have hh := Nat.mul_le_mul_left (2*n) hl
    rw [Nat.mul_add] at hh
    unfold d t
    omega
  have hw : w.length ≤ 2*n*L := by simpa [w] using h₂
  have eq : List.ofFn u ++ frag ω (t+n) (d-n) = w := by
    change block ω t n = u at he
    rw [← he,← show frag ω t n = List.ofFn (block ω t n) by rfl,
      ← frag_cat,Nat.add_sub_of_le h₁]
  refine ⟨(frag ω (t+n) (d-n), e.emit w),mem_product.mpr ⟨mem_short.mpr ?_,e.emit_mem hw⟩,hk,?_⟩
  · rw [frag_length]
    omega
  · have hh := Nat.mul_le_mul_left (2*n) hkl.le
    rw [atDay_interval s ω hh] at hl'
    change m.through (List.ofFn u ++ frag ω (t+n) (d-n)) (e.emit w) e.emb ∈ K j
    rw [eq]
    exact hl'

end Model

end AffineEmbeddings
