import AffineEmbeddings.Average

/-! Splicing a fresh word into a finite uniform path. -/

noncomputable section
namespace AffineEmbeddings
open Finset
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool

variable {T n i : ℕ}

lemma bits_card (n : ℕ) : #(univ : Finset (Bits n)) = 2^n := by
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]

def letter (ω : Bits T) (j : ℕ) : Bool :=
  if h : j < T then ω ⟨j,h⟩ else false

def block (ω : Bits T) (i n : ℕ) : Bits n := fun j => letter ω (i+j.val)

def frag (ω : Bits T) (i n : ℕ) : List Bool := List.ofFn (block ω i n)

@[simp] lemma frag_length (ω : Bits T) (i n : ℕ) : (frag ω i n).length = n :=
  List.length_ofFn

lemma frag_cat (ω : Bits T) (i n m : ℕ) :
    frag ω i (n+m) = frag ω i n ++ frag ω (i+n) m := by
  rw [frag,List.ofFn_add]
  change frag ω i n ++ List.ofFn (fun j : Fin m => letter ω (i+(n+j.val))) = _
  simp only [← Nat.add_assoc]
  rfl

lemma frag_break (ω : Bits T) {i j k : ℕ} (h₁ : i ≤ j) (h₂ : j ≤ k) :
    frag ω i (k-i) = frag ω i (j-i) ++ frag ω j (k-j) := by
  rw [show k-i = (j-i)+(k-j) by omega,frag_cat,Nat.add_sub_of_le h₁]

def edit (ω : Bits T) (i : ℕ) (u : Bits n) : Bits T := fun j =>
  if h : i ≤ j.val ∧ j.val < i+n then u ⟨j.val-i,by omega⟩ else ω j

@[simp] lemma edit_block (ω : Bits T) (i n : ℕ) : edit ω i (block ω i n) = ω := by
  funext j
  rw [edit]
  split
  · rename_i h
    simp only [block,letter,Nat.add_sub_of_le h.1,dif_pos j.isLt]
  rfl

lemma edit_twice (ω : Bits T) (i : ℕ) (u v : Bits n) :
    edit (edit ω i u) i v = edit ω i v := by
  funext j
  unfold edit
  split <;> rfl

lemma block_edit (ω : Bits T) (u : Bits n) (h : i+n ≤ T) :
    block (edit ω i u) i n = u := by
  funext j
  have h₁ : i+j.val < i+n := by omega
  simp [block,letter,edit,h₁,h₁.trans_le h]

lemma frag_edit (ω : Bits T) (u : Bits n) (h : i+n ≤ T) :
    frag (edit ω i u) i n = List.ofFn u := by rw [frag,block_edit _ _ h]

lemma frag_away (ω : Bits T) (u : Bits n) {j k : ℕ} (h : j+k ≤ i ∨ i+n ≤ j) :
    frag (edit ω i u) j k = frag ω j k := by
  unfold frag
  congr 1
  funext v
  unfold block letter
  split
  · unfold edit
    rw [dif_neg]
    simp only
    omega
  rfl

def exchange (i : ℕ) (a : Bits T × Bits n) : Bits T × Bits n :=
  (edit a.1 i a.2, block a.1 i n)

lemma exchange_twice (h : i+n ≤ T) : Function.Involutive (exchange (T:=T) (n:=n) i) := by
  rintro ⟨ω,u⟩
  change (edit (edit ω i u) i (block ω i n), block (edit ω i u) i n) = (ω,u)
  rw [edit_twice,edit_block,block_edit _ _ h]

lemma resample (h : i+n ≤ T) (f : Bits T → ℝ) :
    av univ f = av univ (fun ω => av (univ : Finset (Bits n)) (fun u => f (edit ω i u))) := by
  let g : Bits T × Bits n → ℝ := fun p => f p.1
  have he : av univ g = av univ (fun p => g (exchange i p)) := by
    unfold av
    rw [Fintype.sum_bijective _ (exchange_twice h).bijective g (fun p => g (exchange i p))
      (by intro p; exact congrArg g (exchange_twice h p).symm)]
  rw [← univ_product_univ,av_prod,av_prod] at he
  exact (av_congr (fun x _ => (av_const univ_nonempty (f x)).symm)).trans he

end AffineEmbeddings
