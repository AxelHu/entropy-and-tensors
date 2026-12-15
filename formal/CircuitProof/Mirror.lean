import CircuitProof.Token

/-! A component which loses a colour may absorb its mirror.  Otherwise all
deleted contributions vanish and we can follow just one of the two sides. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable (S : Set D.I) (g : ∀ i, D.W i → F)
    (eq : ∀ x y, ∑ i, g i (D.r i x) = ∑ i, g i (D.r i y))

def twin (j : (join D S).I) (z : (join D S).W j) : F := g j.2.val z

def side (b : Bool) (j : (join D S).I) (z : (join D S).W j) : F :=
  if j.1 = b then g j.2.val z else 0

include eq in
lemma twin_sum (x : (join D S).X) : ∑ j, twin S g j ((join D S).r j x) = 0 := by
  have e := eq x.val.1 x.val.2
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S),
      ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S) (fun i ↦ g i (D.r i x.val.2))] at e
  have u : (∑ i : {i // i ∈ S}, g i.val (D.r i.val x.val.1)) =
      ∑ i : {i // i ∈ S}, g i.val (D.r i.val x.val.2) := by
    exact sum_congr rfl fun i _ ↦ congrArg _ (x.property i i.property)
  rw [u] at e
  change ∑ j : Bool × {i : D.I // i ∉ S}, twin S g j ((join D S).r j x) = 0
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  change (∑ i : {i // i ∉ S}, g i.val (D.r i.val x.val.2)) +
    (∑ i : {i // i ∉ S}, g i.val (D.r i.val x.val.1)) = 0
  rw [add_left_cancel e,add_self]

include eq in
lemma side_sum (z : ∀ i ∈ S, ∀ y, g i y = 0) (b : Bool)
    (x y : (join D S).X) :
    ∑ j, side S g b j ((join D S).r j x) = ∑ j, side S g b j ((join D S).r j y) := by
  have eq' : ∀ l r : D.X,
      (∑ i : {i // i ∉ S}, g i.val (D.r i.val l)) =
      ∑ i : {i // i ∉ S}, g i.val (D.r i.val r) := by
    intro l r
    have u : ∀ w : D.X, (∑ i : {i // i ∈ S}, g i.val (D.r i.val w)) = 0 :=
      fun _ ↦ sum_eq_zero fun i _ ↦ z _ i.property _
    have e := eq l r
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S),
        ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S) (fun i ↦ g i (D.r i r)),
        u,u] at e
    exact add_left_cancel e
  change (∑ j : Bool × {i : D.I // i ∉ S}, side S g b j ((join D S).r j x)) =
    ∑ j : Bool × {i : D.I // i ∉ S}, side S g b j ((join D S).r j y)
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,side]
  cases b
  · simpa using (show (∑ i : {i // i ∉ S}, g i.val ((join D S).r (false,i) x)) =
        ∑ i : {i // i ∉ S}, g i.val ((join D S).r (false,i) y) from eq' x.val.1 y.val.1)
  · simpa using (show (∑ i : {i // i ∉ S}, g i.val ((join D S).r (true,i) x)) =
        ∑ i : {i // i ∉ S}, g i.val ((join D S).r (true,i) y) from eq' x.val.2 y.val.2)

def descend (a : Track O D) (s : Set D.I) (b : Bool) : Set (join D S).I :=
  {k | k.2.val ∈ s ∧ (if Rich a (s \ S) then k.1 else false) = b}

lemma fork {s : Set D.I} (w : Witness a s) (b : Bool) :
    Witness (comp a (tags D S)) (descend S a s b) := by
  obtain ⟨f,e,tr,pr⟩ := w
  by_cases hr : Rich a (s \ S)
  · obtain ⟨idx,r,uniq,off⟩ := pr fun d ↦ by
      obtain ⟨i,q,w,hi⟩ := hr d
      exact ⟨i,q,w,hi.1⟩
    have out : ∀ d, idx d ∉ S := by
      intro d
      obtain ⟨i,q,w,hi⟩ := hr d
      rw [← (uniq _ _ _ w hi.1).1]
      exact hi.2
    have z : ∀ i ∈ S, ∀ y, f i y = 0 := by
      intro i hi
      apply off i
      exact fun d hh ↦ out d (hh ▸ hi)
    simp only [descend,if_pos hr]
    refine ⟨side S f b,side_sum S f e z _,?_,?_⟩
    · rintro k d _ ⟨_,q,_,w,⟨rfl,rfl⟩,_⟩
      obtain ⟨e',t⟩ := tr _ _ _ w
      refine ⟨e',fun y ↦ ?_⟩
      by_cases h : k.1 = b <;> simp [side,h,t]
      rfl
    · intro _
      refine ⟨fun d ↦ (b,⟨idx d,out d⟩),r ^^ b,?_,?_⟩
      · rintro k d _ ⟨_,q,_,w,⟨rfl,rfl⟩,rfl⟩ ⟨hs,hk⟩
        obtain ⟨h₁,h₂⟩ := uniq _ _ _ w hs
        exact ⟨Prod.ext hk (Subtype.ext h₁),by rw [hk,h₂]⟩
      · intro k h y
        unfold side
        split
        · next hk => exact off _ (fun d hh ↦ h d (Prod.ext hk (Subtype.ext hh))) _
        · rfl
  · simp only [descend,if_neg hr]
    cases b
    · simp only [and_true]
      refine ⟨twin S f,
        fun x y ↦ (twin_sum S f e x).trans (twin_sum S f e y).symm,?_,?_⟩
      · rintro k d _ ⟨_,q,_,w,⟨rfl,rfl⟩,_⟩
        exact tr _ _ _ w
      · intro rich
        apply False.elim
        apply hr
        intro d
        obtain ⟨k,_,⟨_,q,_,w,⟨rfl,rfl⟩,_⟩,hs⟩ := rich d
        exact ⟨_,_,w,hs,k.2.property⟩
    · simp only [Bool.false_eq_true,and_false]
      refine ⟨fun _ _ ↦ 0,fun _ _ ↦ rfl,?_,?_⟩
      · rintro k d _ ⟨_,q,_,w',⟨rfl,rfl⟩,_⟩
        obtain ⟨e',_⟩ := tr _ _ _ w'
        exact ⟨e',fun _ ↦ (if_neg (by simp)).symm⟩
      · intro rich
        apply False.elim
        apply hr
        intro d
        obtain ⟨_,_,_,bad⟩ := rich d
        exact bad.elim

theorem duplicate (ha : Good a) : Good (comp a (tags D S)) := by
  obtain ⟨K,fin,B,U,w⟩ := ha
  letI : Fintype K := fin
  refine ⟨K × Bool,inferInstance,fun k ↦ descend S a (B k.1) k.2,?_,fun k ↦ fork S (w k.1) _⟩
  rintro j c _ ⟨_,p,_,ai,⟨rfl,rfl⟩,_⟩
  obtain ⟨i,hi,one⟩ := U _ _ _ ai
  refine ⟨(i,if Rich a (B i \ S) then j.1 else false),⟨hi,rfl⟩,?_⟩
  rintro ⟨l,b⟩ ⟨hl,he⟩
  obtain rfl := one l hl
  exact Prod.ext rfl he.symm

end
end CircuitProof
