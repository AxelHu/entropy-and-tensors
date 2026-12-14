import ReplicaBounds.Rank

/-!
Propagation of a partial local axis through a transmitting set.
Only additive maps and supports enter the final shortening step.
-/
namespace ReplicaBounds

variable {I L V : Type*} [AddCommGroup L] [AddCommGroup V]
variable (π : I → L →+ V)

def onSet (A : Set I) (x : L) := ∀ i, i ∉ A → π i x = 0

def anchor (A : Set I) (i : I) (u : L) :=
  onSet π A u ∧ π i u ≠ 0 ∧
    ∀ z, onSet π A z → π i z = 0 ∨ π i z = π i u

theorem sub_on {A : Set I} {x y : L}
    (h : onSet π A x) (k : onSet π A y) : onSet π A (x-y) :=
  fun i hi => by rw [map_sub,h i hi,k i hi,sub_zero]

theorem transfer {R S : Set I} {i j : I} {u : L}
    (root : i ∈ S) (outside : i ∉ R) (touch : j ∈ S)
    (a : anchor π R j u)
    (line : V → L) (zero : line 0 = 0)
    (supp : ∀ x, onSet π S (line x))
    (meet : ∀ k ∈ S, Function.Bijective (fun x => π k (line x)))
    (minimal : ∀ z, onSet π (R ∪ S) z → π i z ≠ 0 →
      ∀ k ∈ S, k ∉ R → π k z ≠ 0) :
    ∃ w, anchor π ((R ∪ S) \ {j}) i w := by
  classical
  have large {z} (h : onSet π S z) : onSet π (R ∪ S) z :=
    fun k hk => h k (fun e => hk (Or.inr e))
  have hu : onSet π (R ∪ S) u :=
    fun k hk => a.1 k (fun e => hk (Or.inl e))
  have line0 (k) (hk : k ∈ S) (x) :
      π k (line x) = 0 → x = 0 := by
    intro h
    exact (meet k hk).1 (show π k (line x) = π k (line 0) by rw [zero,h,map_zero])
  have kernel (z) (hz : onSet π (R ∪ S) z) (hi : π i z = 0) :
      onSet π R z := by
    intro k hk
    by_cases ks : k ∈ S
    · obtain ⟨x,hx⟩ := (meet k ks).2 (π k z)
      change π k (line x) = π k z at hx
      have he : π i (line x-z) = 0 := by
        by_contra ne
        exact minimal _ (sub_on π (large (supp x)) hz) ne k ks hk
          (by rw [map_sub,hx,sub_self])
      rw [map_sub,hi,sub_zero] at he
      rw [← hx,line0 i root x he,zero,map_zero]
    · exact hz k (fun e => e.elim hk ks)
  obtain ⟨x,hx⟩ := (meet j touch).2 (π j u)
  change π j (line x) = π j u at hx
  have hn : x ≠ 0 := by
    intro h; exact a.2.1 (by rw [← hx,h,zero,map_zero])
  refine ⟨line x-u, ?_, ?_, ?_⟩
  · intro k hk
    by_cases eq : k = j
    · subst k; rw [map_sub,hx,sub_self]
    · exact sub_on π (large (supp x)) hu k
        (fun h => hk ⟨h,eq⟩)
  · rw [map_sub,a.1 i outside, sub_zero]
    exact fun e => hn (line0 i root x e)
  · intro z hz
    have hz' : onSet π (R ∪ S) z :=
      fun k hk => hz k (fun e => hk e.1)
    obtain ⟨y,hy⟩ := (meet i root).2 (π i z)
    change π i (line y) = π i z at hy
    have e := a.2.2 _ (kernel _ (sub_on π (large (supp y)) hz')
      (by rw [map_sub,hy,sub_self]))
    rw [map_sub,hz j (by simp),sub_zero] at e
    rcases e with e|e
    · left; rw [← hy,line0 j touch y e,zero,map_zero]
    · right
      have q : y = x := (meet j touch).1 (e.trans hx.symm)
      rw [map_sub,a.1 i outside,sub_zero,← hy,q]

end ReplicaBounds
