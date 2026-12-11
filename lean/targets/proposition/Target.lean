import Mathlib

open scoped BigOperators

abbrev GraphAssociahedronDifference.WeightedPartition (n : ℕ) :=
  Finset (Finset (Fin n) × Fin n)

noncomputable def GraphAssociahedronDifference.Tubes {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ : Finset (Fin n)).powerset.filter fun B =>
    B.Nonempty ∧ (G.induce (B : Set (Fin n))).Connected

noncomputable def GraphAssociahedronDifference.Components {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (GraphAssociahedronDifference.Tubes G).filter fun B =>
    ∀ C ∈ GraphAssociahedronDifference.Tubes G, B ⊆ C → B = C

noncomputable def GraphAssociahedronDifference.WeightedBond {n : ℕ}
    (G : SimpleGraph (Fin n)) : Finset (GraphAssociahedronDifference.WeightedPartition n) := by
  classical
  exact ((GraphAssociahedronDifference.Tubes G).product
    (Finset.univ : Finset (Fin n))).powerset.filter fun π =>
      (∀ B ∈ π, B.2.val < B.1.card) ∧
      (∀ B ∈ π, ∀ C ∈ π, B ≠ C → Disjoint B.1 C.1) ∧
      (∀ v, ∃ B ∈ π, v ∈ B.1)

def GraphAssociahedronDifference.Bottom (n : ℕ) :
    GraphAssociahedronDifference.WeightedPartition n :=
  (Finset.univ : Finset (Fin n)).image fun v => ({v}, ⟨0, by have := v.isLt; omega⟩)

def GraphAssociahedronDifference.Refines {n : ℕ}
    (lower upper : GraphAssociahedronDifference.WeightedPartition n) : Prop := by
  classical
  exact (∀ A ∈ lower, ∃ B ∈ upper, A.1 ⊆ B.1) ∧
    ∀ B ∈ upper,
      let children := lower.filter fun A => A.1 ⊆ B.1
      let weight := ∑ A ∈ children, A.2.val
      weight ≤ B.2.val ∧ B.2.val ≤ weight + (children.card - 1)

/-- Iteration of the Möbius recurrence from the all-singleton partition.
A strict refinement between valid weighted partitions reduces the number of blocks
when passing from the finer partition to the coarser partition. -/
noncomputable def GraphAssociahedronDifference.BottomMobius {n : ℕ}
    (poset : Finset (GraphAssociahedronDifference.WeightedPartition n))
    (π : GraphAssociahedronDifference.WeightedPartition n) : ℤ := by
  classical
  let bottom := GraphAssociahedronDifference.Bottom n
  exact (Nat.rec (motive := fun _ => GraphAssociahedronDifference.WeightedPartition n → ℤ)
    (fun σ => if σ = bottom then 1 else 0)
    (fun _ previous σ =>
      if σ = bottom then 1 else
        -((poset.filter fun ρ => ρ ≠ σ ∧
          GraphAssociahedronDifference.Refines ρ σ).sum previous))
    n) π

noncomputable def GraphAssociahedronDifference.MobiusPolynomial {n : ℕ}
    (G : SimpleGraph (Fin n)) : Polynomial ℤ := by
  classical
  let poset := GraphAssociahedronDifference.WeightedBond G
  let components := GraphAssociahedronDifference.Components G
  let maximal := poset.filter fun π => π.image Prod.fst = components
  exact ∑ π ∈ maximal,
    Polynomial.C (GraphAssociahedronDifference.BottomMobius poset π) *
      Polynomial.X ^ (∑ B ∈ π, B.2.val)

/-- Proper tubes are the connected vertex sets other than whole components.
A compatible family of tubes indexes a face of the graph associahedron.
The dimension of that face is the dimension of the polytope minus the family size. -/
noncomputable def GraphAssociahedronDifference.AssociahedronH {n : ℕ}
    (G : SimpleGraph (Fin n)) : Polynomial ℤ := by
  classical
  let components := GraphAssociahedronDifference.Components G
  let properTubes := GraphAssociahedronDifference.Tubes G \ components
  let families := properTubes.powerset.filter fun family =>
    ∀ A ∈ family, ∀ B ∈ family, A ≠ B →
      A ⊆ B ∨ B ⊆ A ∨ (Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
  exact ∑ family ∈ families, (Polynomial.X - 1) ^ (n - components.card - family.card)

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    let d := n - (GraphAssociahedronDifference.Components G).card
    let difference := (-1 : Polynomial ℤ) ^ d *
      GraphAssociahedronDifference.MobiusPolynomial G -
        GraphAssociahedronDifference.AssociahedronH G
    (∀ i : ℕ, 0 < i → i < d →
      difference.coeff (i - 1) * difference.coeff (i + 1) ≤ (difference.coeff i) ^ 2) ∧
    (∀ i : ℕ, i ≤ d → 0 < difference.coeff i)
