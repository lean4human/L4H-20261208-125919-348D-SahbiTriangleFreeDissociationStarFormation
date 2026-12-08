import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max

/-- Every vertex of the induced subgraph on `I` has degree less than two. -/
def Sahbi72.IsTwoIndependent {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (I : Finset (Fin n)) : Prop :=
  ∀ v ∈ I, (I.filter (G.Adj v)).card < 2

/-- The dissociation number of a finite simple graph. -/
noncomputable def Sahbi72.betaTwo {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Sahbi72.IsTwoIndependent G)).sup Finset.card

/-- Each outside vertex belongs to a two-leaf star in its extension of `S`.
The star can have additional edges between its leaves in the ambient graph. -/
def Sahbi72.IsTwoStarForming {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  ∀ v, v ∉ S → ∃ (c : Fin n) (L : Finset (Fin n)), L.card = 2 ∧ c ∉ L ∧
    insert c L ⊆ insert v S ∧ (∀ ℓ ∈ L, G.Adj c ℓ) ∧ v ∈ insert c L

/-- A two-star-forming set with no proper two-star-forming subset. -/
def Sahbi72.IsMinimalTwoStarForming {n : ℕ} (G : SimpleGraph (Fin n))
    (S : Finset (Fin n)) : Prop :=
  Sahbi72.IsTwoStarForming G S ∧
    ∀ T : Finset (Fin n), T ⊂ S → ¬ Sahbi72.IsTwoStarForming G T

/-- The maximum size of an inclusion-minimal two-star-forming set. -/
noncomputable def Sahbi72.sfTwo {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter (Sahbi72.IsMinimalTwoStarForming G)).sup Finset.card

/-- Sahbi's Conjecture 7.2, arXiv:2610.03785v2, p. 9. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 3 → Sahbi72.betaTwo G = Sahbi72.sfTwo G
