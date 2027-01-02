/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.Analysis.Complex.RiemannSurface.Differential.GenusOne

/-!
# Serre duality in the divisor model

Let `X` be a compact connected Hausdorff Riemann surface. The residue pairing identifies the
dual of `H¹(X, 𝒪_D)` with the global sections of `Ω_{-D}`. If a meromorphic `1`-form `ω` has
order `E x - (-D) x` at each point `x`, division by `ω` identifies these sections with the
global sections of `𝒪_E`. For `K = div ω` one can take `E = -D + K`. Taking `D = -K` and
`E = K + K` gives `H¹(X, 𝒪_(-K))^* ≃ H⁰(X, 𝒪_(K + K))`, the duality in the divisor model of
the tangent bundle.

In genus one, the zero divisor is canonical because there is a nowhere vanishing holomorphic
`1`-form. Every canonical divisor `K` is then linearly equivalent to zero, so `K + K` is also
linearly equivalent to zero. It follows that `h⁰(K + K) = h¹(-K) = 1`.

## Main definitions and results

* `TauCeti.RiemannSurface.divisorSerreDualityEquivOfOrder` identifies the dual of
  `H¹(X, 𝒪_D)` with the global sections of `𝒪_E` using a form of order `E x - (-D) x`.
* `TauCeti.RiemannSurface.divisorSerreDualityEquivOfOrder_symm_apply_eq_serreDualityMap`
  identifies the inverse on a section of `𝒪_E` with the Serre duality functional of its
  product with `ω`.
* `TauCeti.RiemannSurface.divisorSerreDualityEquiv` specializes to `E = -D + K`.
* `TauCeti.RiemannSurface.tangentDivisorDualityEquiv` specializes to `D = -K` and `E = K + K`.
* `TauCeti.RiemannSurface.IsCanonicalDivisor.linearlyEquivalent_zero_of_genus_eq_one`
  gives the linear equivalence of any canonical divisor to zero in genus one.
* `TauCeti.RiemannSurface.IsCanonicalDivisor.finrank_divisorSheaf_add_self_of_genus_eq_one`:
  `h⁰(K + K) = 1` in genus one.
* `TauCeti.RiemannSurface.IsCanonicalDivisor.finrank_divisorCechCohomology_neg_one_of_genus_eq_one`:
  `h¹(-K) = 1` in genus one.

## References

* Otto Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer, 1981,
  §17 (Serre duality and the divisor sheaves of meromorphic differentials).
* Shuxue Zhuyi's Lean Low-Dimensional Topology identifies quadratic differentials with the
  divisor model of twice a canonical divisor in
  [HolomorphicQuadraticDifferential.lean][quadratic-source], using Wu Xiaobin's
  [Li–Zhong QC formalization][li-zhong-source]. Both developments are released under
  Apache 2.0 ([Lean Low-Dimensional Topology license][reference-license],
  [Li–Zhong QC license][li-zhong-license]).

[quadratic-source]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Riemann/HolomorphicQuadraticDifferential.lean#L56-L101
[li-zhong-source]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/Ch06/S22_RiemannSurfaces.lean#L6615-L6623
[reference-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE
[li-zhong-license]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/External/LiZhongQC/LICENSE
-/

public noncomputable section

open CategoryTheory Opposite
open scoped Manifold

namespace TauCeti.RiemannSurface

open TauCeti.AlgebraicGeometry (WeilDivisor)

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

section OfOrder

variable {D E : WeilDivisor X} (ω : OneForm X) (hω : ∀ x, ω.MeromorphicAt x)
  (ho : ∀ x, ω.order x = ((E x - (-D) x : ℤ) : WithTop ℤ))

/-- Serre duality in the divisor model for a choice of meromorphic `1`-form `ω` with
`ord_x ω = E x - (-D) x` everywhere. A functional on `H¹(X, 𝒪_D)` corresponds to a section of
`Ω_{-D}` by the residue pairing. Dividing this section by `ω` gives a section of `𝒪_E`. -/
def divisorSerreDualityEquivOfOrder :
    Module.Dual ℂ (divisorCechCohomology D 1) ≃ₗ[ℂ] ((divisorSheaf E).obj.obj (op ⊤)) :=
  let sectionsIso := ((sheafSections _ _).obj (op ⊤)).mapIso
    (differentialSheafIsoDivisorSheaf ω hω ho)
  (serreDualityEquiv D).symm.trans <|
    (differentialSheafSectionsEquiv (-D) ⊤).symm.trans sectionsIso.toLinearEquiv

-- Cancel the composites before the inverse is rewritten to the residue functional.
/-- Divisor Serre duality followed by its inverse recovers the functional. -/
@[simp↓ high]
theorem divisorSerreDualityEquivOfOrder_symm_apply_apply
    (φ : Module.Dual ℂ (divisorCechCohomology D 1)) :
    (divisorSerreDualityEquivOfOrder ω hω ho).symm
      (divisorSerreDualityEquivOfOrder ω hω ho φ) = φ :=
  LinearEquiv.symm_apply_apply _ φ

/-- The inverse followed by divisor Serre duality recovers the global section. -/
@[simp↓]
theorem divisorSerreDualityEquivOfOrder_apply_symm_apply
    (s : (divisorSheaf E).obj.obj (op ⊤)) :
    divisorSerreDualityEquivOfOrder ω hω ho
      ((divisorSerreDualityEquivOfOrder ω hω ho).symm s) = s :=
  LinearEquiv.apply_symm_apply _ s

-- Match the inverse before `simp` reduces its dependent carrier types.
/-- The inverse on a global section of `𝒪_E` is the Serre duality functional of
its product with `ω` in `Ω_{-D}`. -/
@[simp↓]
theorem divisorSerreDualityEquivOfOrder_symm_apply_eq_serreDualityMap
    (s : (divisorSheaf E).obj.obj (op ⊤)) :
    (divisorSerreDualityEquivOfOrder ω hω ho).symm s =
      serreDualityMap D (differentialSheafSectionsEquiv (-D) ⊤
        ((differentialSheafIsoDivisorSheaf ω hω ho).inv.hom.app (op ⊤) s)) := by
  simp [divisorSerreDualityEquivOfOrder]

end OfOrder

/-- The divisor form of Serre duality for a meromorphic `1`-form `ω` of finite order everywhere
identifies the dual of `H¹(X, 𝒪_D)` with the global sections of `𝒪_(-D + div ω)`. -/
abbrev divisorSerreDualityEquiv (ω : OneForm X) (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) (D : WeilDivisor X) :
    Module.Dual ℂ (divisorCechCohomology D 1) ≃ₗ[ℂ]
      ((divisorSheaf (-D + ω.divisor)).obj.obj (op ⊤)) :=
  divisorSerreDualityEquivOfOrder (D := D) (E := -D + ω.divisor) ω hω fun x ↦ by
    simpa [WeilDivisor.coeff] using (OneForm.coe_coeff_divisor hω (hω₀ x)).symm

/-- The residue pairing identifies the dual of the first Čech cohomology of the tangent divisor
`-K` with the global sections of `𝒪_(K + K)`, where `K = div ω`. -/
abbrev tangentDivisorDualityEquiv (ω : OneForm X) (hω : ∀ x, ω.MeromorphicAt x)
    (hω₀ : ∀ x, ω.order x ≠ ⊤) :
    Module.Dual ℂ (divisorCechCohomology (-ω.divisor) 1) ≃ₗ[ℂ]
      ((divisorSheaf (ω.divisor + ω.divisor)).obj.obj (op ⊤)) :=
  divisorSerreDualityEquivOfOrder (D := -ω.divisor) (E := ω.divisor + ω.divisor) ω hω fun x ↦ by
    simpa [WeilDivisor.coeff] using (OneForm.coe_coeff_divisor hω (hω₀ x)).symm

/-- On a Riemann surface of genus one, every canonical divisor is linearly equivalent to zero. -/
theorem IsCanonicalDivisor.linearlyEquivalent_zero_of_genus_eq_one {K : WeilDivisor X}
    (hK : IsCanonicalDivisor K) (hg : genus X = 1) :
    (MeromorphicFunction.orderSystem X).LinearlyEquivalent K 0 := by
  obtain ⟨ω, hω, hω₀⟩ :=
    exists_mem_holomorphicOneForms_forall_apply_ne_zero_iff_genus_eq_one.mpr hg
  exact hK.linearlyEquivalent (OneForm.isCanonicalDivisor_zero_of_apply_ne_zero hω hω₀)

/-- In genus one, twice any canonical divisor has a one-dimensional space of global sections. -/
theorem IsCanonicalDivisor.finrank_divisorSheaf_add_self_of_genus_eq_one {K : WeilDivisor X}
    (hK : IsCanonicalDivisor K) (hg : genus X = 1) :
    Module.finrank ℂ ((divisorSheaf (K + K)).obj.obj (op ⊤)) = 1 := by
  have h := hK.linearlyEquivalent_zero_of_genus_eq_one hg
  rw [finrank_divisorSheaf_globalSections_eq_of_linearlyEquivalent (h.add h), add_zero,
    finrank_divisorSheaf_zero]

/-- In genus one, the first Čech cohomology of the divisor sheaf of `-K` is one-dimensional
for any canonical divisor `K`. -/
theorem IsCanonicalDivisor.finrank_divisorCechCohomology_neg_one_of_genus_eq_one
    {K : WeilDivisor X} (hK : IsCanonicalDivisor K) (hg : genus X = 1) :
    Module.finrank ℂ (divisorCechCohomology (-K) 1) = 1 := by
  rw [hK.finrank_divisorCechCohomology_one_eq (-K), sub_neg_eq_add,
    hK.finrank_divisorSheaf_add_self_of_genus_eq_one hg]

end TauCeti.RiemannSurface
