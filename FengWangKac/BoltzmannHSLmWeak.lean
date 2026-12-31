import FengWangKac.BoltzmannHSLmPairLimit

/-! # The integrated very soft Boltzmann equation on every finite interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Packets (variation WeakTest)

namespace Scheme

theorem dynamics (S : Scheme b γ f) (n : ℕ) (ht : 0 ≤ t)
    (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) :
    WeakTest (fun r => velocityLaw (S.path n r)) t (variation (S.law n) (exponent γ n) ψ) ψ := by
  obtain ⟨_,_,_,_,_,hs⟩ := S.regular n t ht
  exact weak_form hs (S.first_law n).folded (S.kinetic n) (right_mem_Icc.mpr ht) hd hK

namespace Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem weak (ht : 0 ≤ t) (hd : ContDiff ℝ 2 ψ) (hK : Curvature ψ K) :
    WeakTest (fun r => velocityLaw (u r)) t (variation b γ ψ) ψ := by
  let P := fun n r => testRate (S.law (φ n)) (exponent γ (φ n)) ψ (S.path (φ n) r)
  let Q := fun r => testRate b γ ψ (u r)
  let μ := (volume : Measure ℝ).restrict (Ioc 0 t)
  have hi (n : ℕ) : Integrable (P n) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
      (S.dynamics (φ n) ht hd hK).integrable
  have hm n := (hi n).aestronglyMeasurable
  have hbound : Integrable (fun _ : ℝ => 1 + S.weakBudget K) μ :=
    integrableOn_const measure_Ioc_lt_top.ne
  have hh (n : ℕ) : ∀ᵐ r ∂μ, ‖P n r‖ ≤ 1 + S.weakBudget K :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => S.rate_bound hd hK _ hr.1.le
  have hp : ∀ᵐ r ∂μ, Tendsto (fun n => P n r) atTop (𝓝 (Q r)) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => (h.tested hd hK hr.1.le).2
  have hq : Integrable Q μ := by
    refine hbound.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hp) ?_
    filter_upwards [hp,ae_all_iff.mpr hh] with r hr hs
    exact le_of_tendsto' hr.norm hs
  have hl := tendsto_integral_of_dominated_convergence _ hm hbound hh hp
  have he (n) : (∫ r, P n r ∂μ) = (∫ v, ψ v ∂velocityLaw (S.path (φ n) t)) -
      (∫ v, ψ v ∂velocityLaw (S.path (φ n) 0)) := by
    rw [(S.dynamics (φ n) ht hd hK).equation,intervalIntegral.integral_of_le ht]
    rfl
  have hψ := curvature_growth hd hK
  have h' := (h.law_limit ht hψ).sub (h.law_limit (le_refl 0) hψ)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hq,?_⟩
  rw [intervalIntegral.integral_of_le ht]
  exact tendsto_nhds_unique h' (hl.congr' (Eventually.of_forall he))

end Limit
end Scheme

end Continuation.Viscosity
end FengWangKac.Boltzmann
