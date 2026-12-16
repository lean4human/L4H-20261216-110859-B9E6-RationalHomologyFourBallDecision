import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Computability.RE

open AlgebraicTopology Manifold
open scoped ContDiff Manifold

abbrev Code37145 := ℕ × List (List ℕ)

def underlying37145 (c : Code37145) : TopCat.{0} :=
  TopCat.of {x : Fin c.1 → ℝ // (∑ i, x i) = 1 ∧ (∀ i, 0 ≤ x i) ∧
    ∃ t ∈ c.2, ∀ i, x i ≠ 0 → i.val ∈ t}

noncomputable def group37145 (R : Type) [CommRing R] (X : TopCat.{0}) (j : ℕ) :
    ModuleCat.{0} R :=
  ((singularHomologyFunctor (ModuleCat R) j).obj (ModuleCat.of R R)).obj X

def pattern37145 (R : Type) [CommRing R] (X : TopCat.{0}) (D : Set ℕ) : Prop :=
  ∀ j, (j ∈ D → Nonempty (group37145 R X j ≃ₗ[R] R)) ∧
    (j ∉ D → Subsingleton (group37145 R X j))

def sphere37145 (R : Type) [CommRing R] (X : TopCat.{0}) : Prop :=
  CompactSpace X ∧ pattern37145 R X {0,3} ∧
    ∃ a : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X,
      letI := a
      IsManifold (𝓡 3) ∞ X

def fills37145 (R : Type) [CommRing R] (X : TopCat.{0}) : Prop :=
  ∃ W : TopCat.{0}, T2Space W ∧ SecondCountableTopology W ∧ CompactSpace W ∧
    pattern37145 R W {0} ∧
    ∃ a : ChartedSpace (EuclideanHalfSpace 4) W,
      letI := a
      IsManifold (𝓡∂ 4) ∞ W ∧ Nonempty (↥((𝓡∂ 4).boundary W) ≃ₜ X)

def test37145 (R : Type) [CommRing R] : Prop :=
  ∃ p : Code37145 → Prop, ComputablePred p ∧
    ∀ c, (∀ t ∈ c.2, ∀ i ∈ t, i < c.1) → sphere37145 R (underlying37145 c) →
      (p c ↔ fills37145 R (underlying37145 c))

def wishpool_target_prop : Prop := test37145 ℚ