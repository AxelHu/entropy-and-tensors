import LayerCriterion.Peel

/-! Layerwise vanishing is sufficient for the prescribed quotient channels. -/
namespace LayerCriterion
open Submodule BiasCompression
noncomputable section
universe u v w
variable {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  {W : Type w} [AddCommGroup W]
  {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W)
  (f : X →ₗ[ℤ] A) (g : Y →ₗ[ℤ] B) (h : Z →ₗ[ℤ] C)

lemma solve (m : ℕ) :
    ∀ {X Y Z : Type u} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
      {A B C : Type v} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Finite A] [Finite B] [Finite C]
      (T : X →ₗ[ℤ] Y →ₗ[ℤ] Z →ₗ[ℤ] W) (f : X →ₗ[ℤ] A) (g : Y →ₗ[ℤ] B)
      (h : Z →ₗ[ℤ] C), Nat.card A + Nat.card B + Nat.card C ≤ m →
      Function.Surjective f → Function.Surjective g → Function.Surjective h →
      Layers T f g h → Factors T f g h := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro X Y Z _ _ _ A B C _ _ _ _ _ _ T f g h hm sf sg sh H
    cases subsingleton_or_nontrivial (A × B × C) with
    | inl hs =>
      refine ⟨0,0,0,fun x y z => ?_⟩
      have e := hs.elim (f x,g y,h z) (0,0,0)
      have u : f x = 0 := congrArg Prod.fst e
      have v : g y = 0 := congrArg (fun a => a.2.1) e
      have w : h z = 0 := congrArg (fun a => a.2.2) e
      simpa using H 1 x y z (by simp [u]) (by simp [v]) (by simp [w])
    | inr ht =>
      obtain ⟨n,hn,π,sp,t,te,kill⟩ := common_pivot (X:=A × B × C)
      haveI : NeZero n := ⟨by have := hn.one_lt;omega⟩
      have ha (a : A) : n • t • a = 0 := congrArg Prod.fst (kill (a,0,0))
      have hb (b : B) : n • t • b = 0 := congrArg (fun x => x.2.1) (kill (0,b,0))
      have hc (c : C) : n • t • c = 0 := congrArg (fun x => x.2.2) (kill (0,0,c))
      rcases on_one hn π sp with p|p|p
      · obtain ⟨K,k,S,lt,sk,L,e⟩ := remove T f g h sf H hn te ha hb hc p
        exact e (ih (Nat.card K+Nat.card B+Nat.card C) (by omega) S k g h le_rfl sk sg sh L)
      · obtain ⟨K,k,S,lt,sk,L,e⟩ := remove _ g h f sg H.rot.rot hn te hb hc ha p
        apply Factors.back
        apply Factors.back
        exact e (ih (Nat.card K+Nat.card C+Nat.card A) (by omega) S k h f le_rfl sk sh sf L)
      · obtain ⟨K,k,S,lt,sk,L,e⟩ := remove _ h f g sh H.rot hn te hc ha hb p
        apply Factors.back
        exact e (ih (Nat.card K+Nat.card A+Nat.card B) (by omega) S k f g le_rfl sk sf sg L)

theorem criterion [Finite A] [Finite B] [Finite C]
    (sf : Function.Surjective f) (sg : Function.Surjective g) (sh : Function.Surjective h) :
    Factors T f g h ↔ Layers T f g h :=
  ⟨Factors.layers,solve _ T f g h le_rfl sf sg sh⟩

#print axioms criterion

end
end LayerCriterion
