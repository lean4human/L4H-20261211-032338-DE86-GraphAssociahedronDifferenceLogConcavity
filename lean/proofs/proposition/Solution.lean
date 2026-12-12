import Target

private theorem GraphAssociahedronDifference.singleton_tubes (G : SimpleGraph (Fin 1)) :
    GraphAssociahedronDifference.Tubes G = {Finset.univ} := by
  classical
  ext block
  simp only [GraphAssociahedronDifference.Tubes, Finset.mem_filter, Finset.mem_powerset,
    Finset.subset_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨v, hv⟩, _⟩
    exact Finset.eq_univ_of_forall fun w => (Subsingleton.elim v w) ▸ hv
  · rintro rfl
    refine ⟨⟨0, Finset.mem_univ _⟩, ?_⟩
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨0, Finset.mem_univ _⟩, fun w => ?_⟩
    rw [Subsingleton.elim w ⟨0, Finset.mem_univ _⟩]

private theorem GraphAssociahedronDifference.singleton_components (G : SimpleGraph (Fin 1)) :
    GraphAssociahedronDifference.Components G = {Finset.univ} := by
  classical
  rw [GraphAssociahedronDifference.Components, GraphAssociahedronDifference.singleton_tubes]
  simp

private theorem GraphAssociahedronDifference.singleton_bond (G : SimpleGraph (Fin 1)) :
    GraphAssociahedronDifference.WeightedBond G = {GraphAssociahedronDifference.Bottom 1} := by
  classical
  have hverts : (Finset.univ : Finset (Fin 1)) = {0} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun a _ => Subsingleton.elim a 0⟩
  have hb : GraphAssociahedronDifference.Bottom 1 = {(Finset.univ, (0 : Fin 1))} := by
    conv_lhs => rw [GraphAssociahedronDifference.Bottom, hverts]
    simp
  rw [GraphAssociahedronDifference.WeightedBond, GraphAssociahedronDifference.singleton_tubes, hb]
  have candidates :
      ({Finset.univ} : Finset (Finset (Fin 1))).product (Finset.univ : Finset (Fin 1)) =
        {(Finset.univ, 0)} := by
    change ({Finset.univ} : Finset (Finset (Fin 1))) ×ˢ (Finset.univ : Finset (Fin 1)) = _
    conv_lhs => rw [Finset.singleton_product, hverts, Finset.map_singleton]
    rfl
  rw [candidates]
  ext π
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · rintro ⟨hsub, _, _, hcov⟩
    obtain ⟨B, hB, _⟩ := hcov 0
    have heq := Finset.mem_singleton.mp (hsub hB)
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨heq ▸ hB, fun _ h => Finset.mem_singleton.mp (hsub h)⟩
  · rintro rfl
    simp

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro h
  let G : SimpleGraph (Fin 1) := ⊥
  have hpos := (h 1 G).2 0 (Nat.zero_le _)
  have hmob : GraphAssociahedronDifference.MobiusPolynomial G = 1 := by
    rw [GraphAssociahedronDifference.MobiusPolynomial, GraphAssociahedronDifference.singleton_bond,
      GraphAssociahedronDifference.singleton_components]
    have hblocks : (GraphAssociahedronDifference.Bottom 1).image Prod.fst = {Finset.univ} := by
      ext block
      simp [GraphAssociahedronDifference.Bottom]
    rw [Finset.filter_singleton, ite_eq_left hblocks, Finset.sum_singleton]
    simp [GraphAssociahedronDifference.BottomMobius, GraphAssociahedronDifference.Bottom]
  have hpoly : GraphAssociahedronDifference.AssociahedronH G = 1 := by
    rw [GraphAssociahedronDifference.AssociahedronH, GraphAssociahedronDifference.singleton_tubes,
      GraphAssociahedronDifference.singleton_components]
    rw [Finset.sdiff_self, Finset.powerset_empty, Finset.filter_singleton,
      ite_eq_left (by simp), Finset.sum_singleton]
    simp
  simp [GraphAssociahedronDifference.singleton_components, hmob, hpoly] at hpos
