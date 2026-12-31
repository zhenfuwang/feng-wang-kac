import FengWangKac.BoltzmannHSLxsCloud

/-! # Projected moment equations with mixed observables -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

def sumMap (c : Fin k → ℝ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ i, c i • (ContinuousLinearMap.proj i : (Fin k → ℝ) →L[ℝ] ℝ)

theorem sumMap_eq (c y : Fin k → ℝ) : sumMap c y = sumTest c y := by
  simp [sumMap,sumTest,ContinuousLinearMap.sum_apply]

theorem sumTest_diff (c : Fin k → ℝ) (n : ℕ) (y v : Fin k → ℝ) :
    fderiv ℝ (fun y => (sumTest c y)^n) y v =
      ((n:ℝ)*(sumTest c y)^(n-1))*sumTest c v := by
  simp_rw [← sumMap_eq]
  have he := (hasDerivAt_pow n (sumMap c y)).comp_hasFDerivAt y (sumMap c).hasFDerivAt
  exact DFunLike.congr_fun he.fderiv v

theorem projected_stable (B : Mixture b γ f I U) (hM : Budget U T M)
    (P : Fin k → Observable) :
    (projected B hM P).Stable (fun _ => 1) := by
  refine ⟨contDiff_const,fun c hc n => ?_⟩
  simp only [one_mul]
  let Φ (x : ℝ) := x^n
  let Q (x : ℝ) := (n:ℝ)*x^(n-1)
  have hq : Continuous Q := by unfold Q; fun_prop
  have hp := regular_combination P hc
  have he : (projected B hM P).test (fun y => sumTest c y ^ n) =
      fun t => Comparison.average (B.mix t) (combination P c) Φ := by
    funext t
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [projected,Φ,scalar_combination P c ((B.mix t).density ω)]

  have hd : (projected B hM P).response (fun y => sumTest c y ^ n) =
      fun t => Comparison.response (B.mix t) (combination P c) (full b γ) Q := by
    funext t
    obtain ⟨J,_,_,hj⟩ := (B.mix t).fisher
    refine integral_congr_ae ?_
    filter_upwards [hj] with ω hω
    simp only [projected,Q,sumTest_diff,scalar_combination P c ((B.mix t).density ω),
      flow_combination P c (dynamics B) ((B.mix t).density ω) hω.2]
  refine ⟨(sumTest_contDiff c).pow n,?_⟩
  constructor
  · intro t ht
    rw [he,hd]
    exact B.chain hp ht hq (hasDerivAt_pow n)
  rw [hd]
  exact B.continuous_response hp hq

end Transport
end FengWangKac.Boltzmann
