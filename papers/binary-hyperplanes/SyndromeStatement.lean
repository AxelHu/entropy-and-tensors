import BinaryHyperplanes
open Finset
open BinaryHyperplanes (K)
namespace BinarySyndromeTests
open BinaryHyperplanes.Syndrome

theorem cosets {I : Type*} [Fintype I] [DecidableEq I] (f g : Finset I→K)
    (h : 3≤Fintype.card I) :
    (∀ A : Finset I,A.card≤2 →
      (∑ X : Finset I,f X*(if A⊆X then 1 else 0)) =
      (∑ X : Finset I,g X*(if A⊆X then 1 else 0))) ↔
    (∀ J : Finset I,Fintype.card I-3<J.card → (∑ X∈J.powerset,(f X-g X))=0) :=
  same_syndrome_iff f g h

end BinarySyndromeTests
