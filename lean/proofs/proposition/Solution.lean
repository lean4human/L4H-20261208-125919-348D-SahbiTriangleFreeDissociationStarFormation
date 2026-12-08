-- trureturing-ref: 6a8f937d37846efcc7c664305f7b5038f5239c57
import Target
import D5.S3.Combinatorics.Graph.StarFormingTriangleFreeRefutation

open D5.S3.Combinatorics.Graph.StarFormingDissociationRefutation

private theorem sahbi72_beta_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Sahbi72.betaTwo G = beta G 2 := by
  unfold Sahbi72.betaTwo beta
  apply congrArg (fun sets : Finset (Finset (Fin n)) => sets.sup Finset.card)
  ext I
  simp only [Finset.mem_filter]
  rfl

private theorem sahbi72_claim_iff : wishpool_target_prop ↔
    D5.S3.Combinatorics.Graph.StarFormingTriangleFreeRefutation.claim := by
  simp only [wishpool_target_prop,
    D5.S3.Combinatorics.Graph.StarFormingTriangleFreeRefutation.claim, sahbi72_beta_eq]
  rfl

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => D5.S3.Combinatorics.Graph.StarFormingTriangleFreeRefutation.result
    (sahbi72_claim_iff.mp h)
