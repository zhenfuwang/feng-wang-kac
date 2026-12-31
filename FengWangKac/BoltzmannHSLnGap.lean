import FengWangKac.BoltzmannHSLnRecover

/-! # Uniform strict entropy production outside every Maxwellian neighborhood -/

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



/-- There is a common positive production threshold outside a prescribed
relative entropy neighborhood. No uniform lower bound on the densities
or their temperatures in a Gaussian envelope is needed. -/
theorem production_gap (hb : PowerAngles b β ν₀ (π/2) l D) (hτ : 0 < τ)
    (w : Velocity) (K B M : ℝ) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      b'.Folded → (∀ x, b x ≤ b' x) → VerySoft γ →
      Controlled f (thermal τ w) K B M → ε ≤ velocityEntropy f (thermal τ w) →
      δ ≤ dissipationRate b' γ f := by
  by_contra! h
  choose laws gammas seq hl he hγ hs hh hd using fun n => h _ (fraction_range n).1
  have ht : Tendsto (fun n => dissipationRate (laws n) (gammas n) (seq n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => rate_nonneg (hs n).density _ _) (fun n => (hd n).le) fraction_limit
  have hv := defect_vanish hb (fun n => (hs n).slice) (fun n => (hs n).third) hl he hγ ht
  obtain ⟨j,hj⟩ := (Controlled.close hs hτ hv hε).exists
  exact (hh j).not_gt hj

theorem stopped_production (hu : LogSolution b γ u t c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) (ht : 0 ≤ t) (hτ : 0 < τ) (w : Velocity)
    (hd : ∀ s ∈ Icc 0 t, δ ≤ dissipationRate b γ (u s)) :
    t * δ + velocityEntropy (u t) (thermal τ w) ≤ velocityEntropy (u 0) (thermal τ w) := by
  have ht' := right_mem_Icc.mpr ht
  obtain ⟨hi,he⟩ := entropy_balance hu hb hγ ht'
  have hh := intervalIntegral.integral_mono_on ht (intervalIntegrable_const (c := δ)) hi hd
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hh
  rw [Damping.thermal_balance hu hb hγ hτ w ht',
    Damping.thermal_balance hu hb hγ hτ w (left_mem_Icc.mpr ht)]
  linarith only [hh,he]

theorem stopped_relaxation (hb : PowerAngles b β ν₀ (π/2) l D) (hτ : 0 < τ)
    (w : Velocity) (K B M A₀ : ℝ) (hε : 0 < ε) :
    ∃ T > (0:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ t c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      b'.Folded → (∀ x, b x ≤ b' x) → VerySoft γ →
      LogSolution b' γ u t c C a A L →
      (∀ s ∈ Icc 0 t, Controlled (u s) (thermal τ w) K B M) →
      velocityEntropy (u 0) (thermal τ w) ≤ A₀ → T ≤ t →
      velocityEntropy (u t) (thermal τ w) < ε := by
  obtain ⟨δ,hδ,h⟩ := production_gap hb hτ w K B M hε
  refine ⟨(|A₀|+1)/δ,by positivity,?_⟩
  intro b' γ t c C a A L u hl he hγ hu hs h₀ ht
  have ht' := (show 0 < (|A₀|+1)/δ by positivity).le.trans ht
  by_contra! ha
  have hd (s : ℝ) (hS : s ∈ Icc 0 t) : δ ≤ dissipationRate b' γ (u s) :=
    h hl he hγ (hs s hS) (ha.trans (Damping.entropy_antitone hu hl hγ hτ w
      hS (right_mem_Icc.mpr ht') hS.2))
  linarith only [(stopped_production hu hl hγ ht' hτ w hd).trans h₀,
    hε,ha,(div_le_iff₀ hδ).mp ht,le_abs_self A₀]

end Continuation.Viscosity
end FengWangKac.Boltzmann
