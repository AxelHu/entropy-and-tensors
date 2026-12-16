import ArithmeticCloud.Slabs

/-! Free binary words, read from their primitive residue in the order. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


namespace Q

def val : List Bool → Q
  | [] => 1
  | a::w => gen a * val w

theorem val_norm (w : List Bool) : N (val w) = 2^w.length := by
  induction w with
  | nil => simp [val]
  | cons a w h => simp [val,N_mul,h,pow_succ']

theorem val_leader (a : Bool) (w : List Bool) : leader (gen a * val w) a := by
  induction w generalizing a with
  | nil => simpa [val] using lead_gen a
  | cons b w h => exact lead_product a (h b)

theorem val_injective : Function.Injective val := by
  intro a b h
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons c w =>
      have h' := congrArg N h
      rw [val_norm,val_norm,List.length_cons,List.length_nil,pow_zero,pow_succ] at h'
      omega
  | cons c w ih =>
    cases b with
    | nil =>
      have h' := congrArg N h
      rw [val_norm,val_norm,List.length_cons,List.length_nil,pow_zero,pow_succ] at h'
      omega
    | cons d z =>
      have h' := val_leader d z
      change gen c * val w = gen d * val z at h
      rw [← h] at h'
      obtain rfl := lead_unique (val_leader c w) h'
      have he := ih (cancel (by simp) h)
      rw [he]

def words : ℕ → Finset Q
  | 0 => {1}
  | n+1 => ((words n).image (fun p => gen false * p)) ∪
           ((words n).image (fun p => gen true * p))

theorem words_iff {n : ℕ} {p : Q} :
    p ∈ words n ↔ ∃ w : List Bool, w.length = n ∧ val w = p := by
  induction n generalizing p with
  | zero => simp [words,val,eq_comm]
  | succ n ih =>
    rw [words,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨q,h,rfl⟩|⟨q,h,rfl⟩)
      · obtain ⟨w, hw, rfl⟩ := ih.mp h
        exact ⟨false::w,by simp [hw],rfl⟩
      · obtain ⟨w, hw, rfl⟩ := ih.mp h
        exact ⟨true::w,by simp [hw],rfl⟩
    · rintro ⟨(_|⟨a,w⟩),h,rfl⟩
      · simp at h
      have hw : val w ∈ words n := ih.mpr ⟨w, by simpa using h, rfl⟩
      cases a
      · exact Or.inl ⟨val w,hw,rfl⟩
      · exact Or.inr ⟨val w,hw,rfl⟩

theorem word_leader (a : Bool) {n : ℕ} {p : Q} (hp : p ∈ words n) :
    leader (gen a * p) a := by
  obtain ⟨w, _, rfl⟩ := words_iff.mp hp
  exact val_leader a w

theorem word_norm {n : ℕ} {p : Q} (hp : p ∈ words n) : N p = 2^n := by
  obtain ⟨w, rfl, rfl⟩ := words_iff.mp hp
  exact val_norm w

theorem words_card (n : ℕ) : (words n).card = 2^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h : Disjoint ((words n).image (fun p => gen false * p))
        ((words n).image (fun p => gen true * p)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,he⟩ := mem_image.mp hy
      have ht := word_leader true hq
      rw [he] at ht
      exact Bool.false_ne_true (lead_unique (word_leader false hp) ht)
    have hi (a : Bool) : Function.Injective (fun p => gen a * p) :=
      fun _ _ e => cancel (by simp) e
    rw [words,card_union_of_disjoint h,card_image_of_injective _ (hi false),
      card_image_of_injective _ (hi true),ih,pow_succ]
    omega

theorem gap_symm (p q : Q) : gap p q = gap q p := by unfold gap; ring

theorem gap_prefix (a : Bool) (p q : Q) (h : N p = N q) :
    gap (gen a*p) (gen a*q) = 4*gap p q := by
  rw [gap_equal _ _ (by rw [N_mul,N_mul,h]), gap_equal p q h, bar_mul, assoc,
    ← assoc (bar (gen a)),bar_self,N_gen,scale_mul,one_mul,mul_scale,scale_h₂,scale_h₃]
  ring

end Q

end ArithmeticCloud
