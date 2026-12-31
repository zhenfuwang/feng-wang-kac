import FengWangKac.BoltzmannHSEabTime

/-! # The sharp weighted density and Fisher estimates for viscosity limits -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

/-- Both Riesz potentials have a common integrable-in-time bound on compact
velocity sets. Its dependence on the center is polynomial. The exceptional
set of times is independent of the center. -/
def RieszBound (ν₀ : ℝ) (f : Velocity → ℝ) (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ R > (0:ℝ), ∃ d : ℝ → ℝ, (∀ t, 0 ≤ d t) ∧
    Expected volume d (2*Fisher.information f) ∧
    ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ m ≥ (1:ℝ), ∀ x, ‖x‖ ≤ m →
      Expected volume (weightedGradient (canonical (u t)) x ν₀) (R*m^22*(2+d t)) ∧
      Expected volume (weightedMass (u t) x ν₀) (R*m^22*(2+d t))

theorem Scheme.Limit.riesz (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) : RieszBound ν₀ f u := by
  obtain ⟨R,hR,he⟩ := S.riesz hb hu
  let d := fun t => (S.limitCost φ t).toReal
  have hd (t) : 0 ≤ d t := ENNReal.toReal_nonneg
  refine ⟨R,hR,d,hd,S.time_budget φ,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi,ae_restrict_of_ae (S.finite_cost φ)] with t ht hc
  intro m hm x hx
  have ht' := (mem_Ioi.mp ht).le
  have hd' := hd t
  have hf := S.cost_frequently (mem_Ioi.mp ht) hc
  have hh (n : ℕ) := he (φ n) t ht' m hm x hx
  have hk (n : ℕ) (hn : S.dissipation (φ n) t ≤ 1+(S.limitCost φ t).toReal) :
      R*m^22*(1+S.dissipation (φ n) t) ≤ R*m^22*(2+d t) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold d
    linarith
  exact ⟨h.gradient_weight ht' (h.canonical_slice ht') (by positivity)
      (hf.mono fun n hn => (hh n).1.trans (hk n hn)),
    h.mass_weight ht' (fun n => (hh n).2.integrable)
      (hf.mono fun n hn => (hh n).2.trans (hk n hn))⟩

end FengWangKac.Boltzmann.Continuation.Viscosity
