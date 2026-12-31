import FengWangKac.BoltzmannHSLnBalance

/-! # Global dissipative solutions with all polynomial moments -/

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



/-- A conservative weak curve with integrable physical entropy production
and the entropy inequality starting at each time, including the initial time. -/
structure DissipativeSolution (b : Angular) (γ : ℝ) (f : Velocity → ℝ)
    (u : ℝ → Velocity → ℝ) : Prop extends WeakSolution b γ f u where
  entropy : ∀ t ≥ 0, Integrable (fun v => log (u t v)*u t v)
  decreasing : AntitoneOn (fun t => boltzmannEntropy (u t)) (Ici 0)
  dissipation : ∀ s ≥ 0, ∀ t ≥ s, (∫⁻ r in Ioc s t, production b γ (u r)) ≤
    ENNReal.ofReal (boltzmannEntropy (u s) - boltzmannEntropy (u t))
  thermalEntropy : ∀ T > (0:ℝ), ∀ w, ∀ t ≥ 0,
    Integrable (fun v => u t v * log (u t v / thermal T w v)) ∧
    0 ≤ velocityEntropy (u t) (thermal T w) ∧
    velocityL1 (u t) (thermal T w) ≤ √(2*velocityEntropy (u t) (thermal T w))
  monotone : ∀ T > (0:ℝ), ∀ w, AntitoneOn (fun t => velocityEntropy (u t) (thermal T w)) (Ici 0)

theorem Scheme.Limit.dissipative {S : Scheme b γ f} (h : S.Limit φ u) :
    DissipativeSolution b γ f u :=
  ⟨h.solution,fun _ ht => (h.boltzmann ht).1,h.boltzmann_antitone,fun _ hs _ => h.dissipation hs,
    fun _ hT w _ ht => ⟨(h.relative ht hT w).1,h.nonnegative ht hT w,h.pinsker ht hT w⟩,
    fun _ => h.monotone⟩

theorem DissipativeSolution.production_integrable
    (h : DissipativeSolution b γ f u) (hs : 0 ≤ s) (hst : s ≤ t) :
    IntegrableOn (fun r => (production b γ (u r)).toReal) (Ioc s t) :=
  integrable_toReal_of_lintegral_ne_top (production_meas b γ h.joint).aemeasurable
    ((h.dissipation _ hs _ hst).trans_lt ENNReal.ofReal_lt_top).ne

theorem DissipativeSolution.production_finite
    (h : DissipativeSolution b γ f u) (hs : 0 ≤ s) (hst : s ≤ t) :
    ∀ᵐ r ∂volume.restrict (Ioc s t), production b γ (u r) < ⊤ :=
  ae_lt_top (production_meas b γ h.joint)
    ((h.dissipation _ hs _ hst).trans_lt ENNReal.ofReal_lt_top).ne

theorem global_dissipative (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hc : γ + ν₀ ≤ -2) :
    ∃ u, DissipativeSolution b γ f u := by
  obtain ⟨S⟩ := scheme_exists hf hb hγ hg hd hc
  obtain ⟨φ,u,h⟩ := S.limit_exists
  exact ⟨u,h.dissipative⟩

end Continuation.Viscosity
end FengWangKac.Boltzmann
