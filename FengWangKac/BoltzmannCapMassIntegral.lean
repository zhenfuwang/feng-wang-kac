import FengWangKac.BoltzmannCapMassBalance
import FengWangKac.BoltzmannHSEahSupport

/-! # Reduction of velocity-restricted collision integrals to two velocities -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

def test (f : Velocity → ℝ) (x : Velocity) (r : ℝ) (e : Event) :=
  product f f e.1 * move (cap r) x e.1 e.2

def drift (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (r : ℝ)
    (U : Set Pair) :=
  ∫ p in U, tested b γ (cap r) f x p

theorem as_events (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (x : Velocity) (r : ℝ)
    (e : Event) :
    full b γ e * test f x r e = eventsTest b γ (cap r) f x e := by
  rw [test,eventsTest,action_eq]
  exact mul_left_comm _ _ _

theorem primary_int (hi : Integrable (test f x r) (full b γ).law) :
    Integrable (eventsTest b γ (cap r) f x) events := by
  have hh := (full b γ).pair.law_integrable.mp hi
  change Integrable (fun e => full b γ e * test f x r e) events at hh
  simpa only [as_events] using hh

theorem secondary_int (hi : Integrable (test f x r) (full b γ).law) :
    Integrable (tested b γ (cap r) f x) := by
  have h := (primary_int hi).integral_prod_left
  exact h.congr (ae_of_all _ fun p => (tested_eq b γ (cap r) f x p).symm)

theorem drift_eq (hi : Integrable (test f x r) (full b γ).law)
    {U : Set Pair} (hu : MeasurableSet U) :
    drift b γ f x r U = ∫ e in Prod.fst ⁻¹' U, test f x r e ∂(full b γ).law := by
  have hs : MeasurableSet ((Prod.fst : Event → Pair) ⁻¹' U) := measurable_fst hu
  have hj := (full b γ).pair.law_integral ((Prod.fst ⁻¹' U).indicator (test f x r))
  change (∫ e, (Prod.fst ⁻¹' U).indicator (test f x r) e ∂(full b γ).law) =
    ∫ e : Event, full b γ e * (Prod.fst ⁻¹' U).indicator (test f x r) e ∂events at hj
  have he : (fun e : Event => full b γ e * (Prod.fst ⁻¹' U).indicator (test f x r) e) =
      (Prod.fst ⁻¹' U).indicator (eventsTest b γ (cap r) f x) := by
    funext e
    by_cases h : e ∈ Prod.fst ⁻¹' U <;> simp [h,as_events]
  rw [drift,← integral_indicator hu,← integral_indicator hs,hj,he,
    integral_prod _ ((primary_int hi).indicator hs)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p ∈ U <;> simp [hp,tested_eq]

theorem drift_swap_zero (hi : Integrable (test f x r) (full b γ).law)
    {U : Set Pair} (hu : MeasurableSet U) (hs : ∀ p : Pair, p.swap ∈ U ↔ p ∈ U)
    (hz : ∀ p ∈ U, ∀ σ, combined r x p σ = 0) : drift b γ f x r U = 0 := by
  rw [drift_eq hi hu,← integral_indicator (measurable_fst hu)]
  let a := (Prod.fst ⁻¹' U).indicator (test f x r)
  have hm := (full b γ).exchange_preserving.integral_comp' a
  have he : (fun e => a (exchange e)) = fun e => -a e := by
    funext e
    change (Prod.fst ⁻¹' U).indicator (test f x r) (exchange e) =
      -((Prod.fst ⁻¹' U).indicator (test f x r) e)
    by_cases hp : e.1 ∈ U
    · rw [indicator_of_mem (show exchange e ∈ Prod.fst ⁻¹' U from (hs _).mpr hp),
        indicator_of_mem (show e ∈ Prod.fst ⁻¹' U from hp)]
      have h := hz e.1 hp e.2
      rw [combined] at h
      change f e.1.2*f e.1.1*move (cap r) x e.1.swap (-e.2) =
        -(f e.1.1*f e.1.2*move (cap r) x e.1 e.2)
      rw [mul_comm (f e.1.2),eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h),mul_neg]
    rw [indicator_of_notMem (show exchange e ∉ Prod.fst ⁻¹' U from mt (hs _).mp hp),
      indicator_of_notMem (show e ∉ Prod.fst ⁻¹' U from hp),neg_zero]
  rw [he,integral_neg] at hm
  change (∫ e, a e ∂(full b γ).law) = 0
  linarith only [hm]

end CapMass
end FengWangKac.Boltzmann.Continuation.Viscosity
