/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.JordanCurve.Basic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import Mathlib.Tactic.TypeStar

/-!
# Invariance of domain for Jordan curves

The homeomorphism with the circle lets us apply invariance of domain to a Jordan curve.

## Main results

* `TauCeti.IsJordanCurve.eq_of_subset` proves that nested Jordan curves coincide.
* `TauCeti.IsJordanCurve.not_injOn_inter_of_max` excludes injectivity for a continuous real-valued
  function attaining a maximum on a relatively open neighborhood in a Jordan curve.
-/

public section

open Function Set

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {C D U : Set X}

/-- A Jordan curve contained in another Jordan curve is the whole curve. -/
theorem IsJordanCurve.eq_of_subset (hC : IsJordanCurve C) (hD : IsJordanCurve D)
    (hDC : D ⊆ C) : D = C := by
  obtain ⟨eC⟩ := isJordanCurve_iff.mp hC
  obtain ⟨eD⟩ := isJordanCurve_iff.mp hD
  let g : Circle → Circle := eC ∘ inclusion hDC ∘ eD.symm
  have hg : Continuous g :=
    eC.continuous.comp ((continuous_inclusion hDC).comp eD.symm.continuous)
  have hginj : Injective g :=
    eC.injective.comp ((inclusion_injective hDC).comp eD.symm.injective)
  have hsurj : Surjective g :=
    hg.surjective_of_injective (E := EuclideanSpace ℝ (Fin 1)) (F := EuclideanSpace ℝ (Fin 1))
      hginj rfl
  exact eq_of_inclusion_surjective (hsurj.of_comp_left eC.injective).of_comp

/-- A real-valued function that is continuous on a relatively open neighborhood in a Jordan curve
and attains a maximum there cannot be injective on that neighborhood. -/
theorem IsJordanCurve.not_injOn_inter_of_max (hC : IsJordanCurve C) (hU : IsOpen U)
    {x : X} (hxC : x ∈ C) (hxU : x ∈ U) {f : X → ℝ} (hf : ContinuousOn f (C ∩ U))
    (hmax : ∀ y ∈ C ∩ U, f y ≤ f x) : ¬ InjOn f (C ∩ U) := by
  intro hinj
  obtain ⟨e⟩ := isJordanCurve_iff.mp hC
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) C := e.symm.chartedSpace
  let V : Set C := Subtype.val ⁻¹' U
  let g : C → ℝ := f ∘ Subtype.val
  have hV : IsOpen V := hU.preimage continuous_subtypeVal
  have hmaps : MapsTo Subtype.val V (C ∩ U) := fun y hy ↦ ⟨y.property, hy⟩
  have hopen : IsOpen (g '' V) :=
    hV.image_of_continuousOn_of_injOn (E := EuclideanSpace ℝ (Fin 1)) (F := ℝ)
      (hf.comp continuous_subtypeVal.continuousOn hmaps)
      (hinj.comp Subtype.val_injective.injOn hmaps) (by simp)
  have hbound : g '' V ⊆ Iic (f x) :=
    image_subset_iff.mpr fun y hy ↦ hmax y (hmaps hy)
  have hmem : f x ∈ g '' V := ⟨⟨x, hxC⟩, hxU, rfl⟩
  simpa [interior_Iic] using interior_maximal hbound hopen hmem

end TauCeti
