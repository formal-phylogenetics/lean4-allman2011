module

public import Allman2011.Rootings.Statements
public import Phylogenetics.MSC.Classify
public import Allman2011.Basic.Analysis.SpecialFunctions.Exp
public import Phylogenetics.Hierarchy.RootLocation

/-!
# Five taxa: common helpers

Helpers for the five-taxon arguments (Proposition 8, `Allman2011.Identifiability.Proposition8`, and
Appendix C, `Allman2011.AppendixC.FiveTaxa`):

* `five_exp_bounds`: `0 < exp (-ℓ) < 1` for the length `ℓ` of an edge of a species tree;
* `five_unrootedLength_mem`, `five_unrootedLength_compl_mem`, `five_unrootedLength_both`: the
  length of a split `S | T` of the unrooted tree, when exactly one of `S`, `T`, or both, are
  clusters of the rooted tree;
* `five_sameRootedMetricTree_of_lengths`: two species trees with the same hierarchy
  `hierarchyOf C` and the same lengths above the clusters of `C` have the same rooted metric
  tree.
-/

@[expose] public section

namespace Allman2011

open Phylogenetics

open Finset Real

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `exp (-ℓ)` lies in `(0, 1)` for the length `ℓ` of an edge of a species tree. -/
theorem five_exp_bounds (τ : SpeciesTree X) {A : Finset X} (hA : A ∈ τ.clusters)
    (hAu : A ≠ univ) : 0 < exp (-τ.length A) ∧ exp (-τ.length A) < 1 :=
  ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 (τ.length_pos A hA hAu))⟩

/-- The length of the split `S | T` (`T = Sᶜ`) when `S` is a cluster and `T` is not. -/
theorem five_unrootedLength_mem (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hS : S ∈ τ.clusters) (hSu : S ≠ univ) (hT : T ∉ τ.clusters) :
    τ.unrootedLength S = τ.length S := by
  subst hST
  exact rl_unrootedLength_eq_length τ hS hSu hT

/-- The length of the split `S | T` (`T = Sᶜ`) when `T` is a cluster and `S` is not. -/
theorem five_unrootedLength_compl_mem (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hT : T ∈ τ.clusters) (hTu : T ≠ univ) (hS : S ∉ τ.clusters) :
    τ.unrootedLength S = τ.length T := by
  subst hST
  rw [← τ.unrootedLength_compl S]
  exact rl_unrootedLength_eq_length τ hT hTu (by rwa [compl_compl])

/-- The length of the split `S | T` (`T = Sᶜ`) when both `S` and `T` are clusters (the root lies
on the edge of the split). -/
theorem five_unrootedLength_both (τ : SpeciesTree X) {S T : Finset X} (hST : Sᶜ = T)
    (hS : S ∈ τ.clusters) (hSu : S ≠ univ) (hT : T ∈ τ.clusters) (hTu : T ≠ univ) :
    τ.unrootedLength S = τ.length S + τ.length T := by
  have hne : S ≠ T := by
    intro hST'
    obtain ⟨x, hx⟩ := τ.nonempty_of_mem S hS
    have hx' : x ∈ T := hST' ▸ hx
    rw [← hST, mem_compl] at hx'
    exact hx' hx
  unfold SpeciesTree.unrootedLength
  rw [← Finset.sum_pair hne]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext C
  simp only [mem_filter, mem_insert, mem_singleton, hST]
  constructor
  · rintro ⟨-, -, hC⟩
    exact hC
  · rintro (rfl | rfl)
    · exact ⟨hS, hSu, Or.inl rfl⟩
    · exact ⟨hT, hTu, Or.inr rfl⟩

/-- A member of `hierarchyOf C` with at least two elements, other than `univ`, lies in `C`. -/
theorem five_mem_of_mem_hierarchyOf {C : Finset (Finset X)} {A : Finset X}
    (hA : A ∈ hierarchyOf C) (h2 : 2 ≤ #A) (hu : A ≠ univ) : A ∈ C := by
  unfold hierarchyOf at hA
  rcases mem_insert.1 hA with rfl | hA
  · exact absurd rfl hu
  rcases mem_union.1 hA with hA | hA
  · exact hA
  obtain ⟨x, -, rfl⟩ := mem_image.1 hA
  simp at h2

/-- Two species trees with the same hierarchy `hierarchyOf C` and the same lengths above the
clusters of `C` have the same rooted metric tree. -/
theorem five_sameRootedMetricTree_of_lengths {τ τ' : SpeciesTree X} {C : Finset (Finset X)}
    (h : τ.clusters = hierarchyOf C) (h' : τ'.clusters = hierarchyOf C)
    (hl : ∀ A ∈ C, τ.length A = τ'.length A) : τ.SameRootedMetricTree τ' :=
  ⟨h.trans h'.symm, fun A hA h2 hu => hl A (five_mem_of_mem_hierarchyOf (h ▸ hA) h2 hu)⟩

end Allman2011
