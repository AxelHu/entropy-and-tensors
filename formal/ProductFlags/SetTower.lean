import ProductFlags.Towers
import Mathlib.Data.ZMod.Basic

/-! The infinite Boolean group attains the lower envelope. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section
open scoped Pointwise
open Multiplicative

abbrev Bits := Multiplicative (ℕ → ZMod 2)

private def extBit (k : ℕ) (f : Fin k → ZMod 2) : Bits :=
  ofAdd fun i => if h : i < k then f ⟨i,h⟩ else 0

private theorem inject_ext (k : ℕ) : Function.Injective (extBit k) := by
  intro f g e
  ext i
  have h := congrFun (congrArg toAdd e) i.val
  simpa [extBit,i.isLt] using h

open Classical in
private def cube (k : ℕ) : Finset Bits := Finset.univ.image (extBit k)

private theorem size_cube (k : ℕ) : #(cube k) = 2^k := by
  classical
  rw [cube,card_image_of_injective _ (inject_ext k),card_univ,Fintype.card_fun,
    ZMod.card,Fintype.card_fin]

private theorem bit_mem {k : ℕ} {x : Bits} :
    x ∈ cube k ↔ ∀ i ≥ k, x.toAdd i = 0 := by
  classical
  rw [cube,mem_image]
  constructor
  · rintro ⟨f,_,rfl⟩ i h
    simp [extBit,not_lt.mpr h]
  · intro h
    refine ⟨fun i => x.toAdd i.val,mem_univ _,?_⟩
    apply toAdd.injective
    funext i
    by_cases hi : i < k
    · simp [extBit,hi]
    · simp [extBit,hi,h _ (not_lt.mp hi)]

theorem group_example [DecidableEq Bits] :
    ∃ A : ℕ → Finset Bits, Monotone A ∧ (∀ n, #(A n) = n) ∧
      ∀ n, 1 ≤ n → #(A (n+1) * A (n+1)) = block n := by
  have mc : Monotone cube :=
    fun _ _ h _ he => bit_mem.mpr (fun i hi => bit_mem.mp he i (h.trans hi))
  have add (k : ℕ) (X : Finset Bits) (h : X ≤ cube k) (e : #X < #(cube k)) :
      ∃ Y : Finset Bits, X ≤ Y ∧ Y ≤ cube k ∧ #Y = #X + 1 := by
    obtain ⟨x,hx,nx⟩ := exists_mem_notMem_of_card_lt_card e
    exact ⟨insert x X,subset_insert _ _, insert_subset hx h,card_insert_of_notMem nx⟩
  obtain ⟨A,ma,ea,ba⟩ := thread Finset.card cube mc size_cube ∅ rfl
    (fun k => empty_subset _) add
  refine ⟨A,ma,ea,forced (group_schedule A A ma ma ea ea) ?_⟩
  intro n k e
  refine le_trans (card_le_card ?_) (size_cube k).le
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  refine bit_mem.mpr ?_
  intro i hi
  change (x.toAdd i + y.toAdd i = 0)
  rw [bit_mem.mp (ba (n+1) k e hx) _ hi, bit_mem.mp (ba (n+1) k e hy) _ hi,zero_add]
end

end ProductFlags
