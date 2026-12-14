import ArityCost.Spark
import ArityCost.Isolate
import ArityCost.Bills

/-! Cheap labels admit a common witness for a single color. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

include h in
lemma sides (S : Finset (Slots m)) (sz : S.card = m) :
    ∃ f : Slots m → Bool, ∀ d : Bool, ∃ s ∉ S, f s = d := by
  have z : 1 < Sᶜ.card := by
    rw [card_compl,Fintype.card_fin,sz]
    have := h.many
    omega
  obtain ⟨u,hu,v,hv,g⟩ := Finset.one_lt_card.mp z
  refine ⟨fun s => decide (s = u),?_⟩
  rintro (_|_)
  · exact ⟨v,mem_compl.mp hv,by simp [Ne.symm g]⟩
  exact ⟨u,mem_compl.mp hu,by simp⟩

variable {h} {K : h.labels p}

lemma hit (hp : p.Prime) (e : h.cheap K) :
    ∃ (t : ℕ) (x : Slots m → h.space p), (∀ s, p^t • x s ∈ K s) ∧
      p^t • h.joint p x ≠ 0 := by
  obtain ⟨i,S,sz,bad⟩ := free_set hp e
  obtain ⟨f,df⟩ := h.sides S sz
  obtain ⟨r,piv⟩ := common hp e i f
  have pick (s : Slots m) : ∃ x : h.space p, p^h.stair.test i • x ∈ K s ∧
      (s ∈ S → x.2 = 0 ∧ ¬dv p (row m i) (∑ j, h.primeRow p x j)) ∧
      (s ∉ S → (∀ j, j ≠ i → x.2 j = 0) ∧ ¬dv p 1 ((x.2 i r).val:ℤ) ∧
        ∀ j, side (f s) j r → dv p 1 ((x.2 i j).val:ℤ)) := by
    by_cases g : s ∈ S
    · obtain ⟨x,b,k,z⟩ := h.failed i (K s) (bad s g)
      exact ⟨x,k,fun _ => ⟨b,z⟩,fun q => (q g).elim⟩
    obtain ⟨z,k,q,v⟩ := piv s
    refine ⟨h.embed i p z,k,fun u => (g u).elim,fun _ => ⟨?_,?_,?_⟩⟩
    · intro j u;funext t;simp [embed,Ne.symm u]
    · exact fun y => q ((h.spare_unit i z r).mp y)
    exact fun j y => (h.spare_unit i z j).mpr (v j y)
  choose x k a u using pick
  refine ⟨h.stair.test i,x,k,?_⟩
  have l := h.front_small hp i S x sz (fun s hs => (a s hs).2)
  have g : ¬dv p 1 (h.back i S x) := by
    refine h.unit_back hp i S x r (fun s e => (u s e).2.1) ?_
    intro j q
    rcases q.lt_or_gt with c|c
    · obtain ⟨s,hs,v⟩ := df true
      exact ⟨s,hs,(u s hs).2.2 j (by rw [v];exact c)⟩
    obtain ⟨s,hs,v⟩ := df false
    exact ⟨s,hs,(u s hs).2.2 j (by rw [v];exact c)⟩
  intro y
  rw [h.isolate i S x sz (fun s hs => (a s hs).1) (fun s hs => (u s hs).1),
    ←map_nsmul] at y
  have q := grow_faithful hp _ _ y
  rw [h.factor,nsmul_eq_mul,←Int.cast_natCast,←Int.cast_mul,Nat.cast_pow,dv.cast] at q
  have d : dv p (m*row m i) (h.front i S x * h.back i S x) :=
    q.drop hp (h.exact_level i).symm.le
  have pos := Nat.mul_pos h.pos (h.row_pos i)
  have one : m*row m i - 1 + 1 = m*row m i := by omega
  exact nondvd_mul (a:=m*row m i-1) (b:=0) hp (by rw [one];exact l) g (by simpa [one] using d)

end Scale

end
end ArityCost
