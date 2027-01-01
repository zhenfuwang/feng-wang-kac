import FengWangKac.BoltzmannDelayedEnvelope

/-! # A logarithmic lower bound on delayed gradient integrals at a first loss -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W : Rate} {α q x y z F G r₀ : ℝ}
variable {X : Spin} {P : Spin × Velocity → ℝ} {p : Pair} {e : Event}
variable {Z Φ : ℝ → ℝ}
variable {J : ℝ} {W' : Rate} {E : Event → ℝ}

open ParticleFI ParticleFI.Marginal KacFisherPropagation
variable {seq : ℕ → Velocity → ℝ} {ρ₀ : ℝ}
variable {U₀ : ∀ k, ℝ → Configuration k → ℝ} {r₁ : ℕ → ℝ}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : ∀ k, Configuration k → ℝ}
variable {F₁ : ℕ → Configuration k → ℝ} {i j₁ : Fin k}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Λ₀ : DeFinetti Y I} {σ : Direction}
variable {P₁ : Configuration (k+1) → ℝ} {i₁ : Fin (k+1)} {V : Configuration k}

variable {Φ₁ Φ₂ Q Z₁ : ℝ → ℝ} {p₀ : Polynomial ℝ}
variable {A₀ : Mixture b γ f I U₀}
variable {τ₀ a₀ a₁ q₀ q₁ r₂ r₃ : ℝ}
variable {a₀' a₁' q₀' q₁' : Velocity → ℝ} {V₁ : ℝ → Velocity → ℝ}
variable {χ : ℝ → ℝ → ℝ}
variable {A₁ : Velocity → ℝ}

open Fluctuation

variable {K₀ K₁ L₁ B₁ E₁ : ℝ}
variable {D₀ : Parameters γ κ n} {D₁ : ℕ → Parameters γ κ n}
variable {B₂ E₂ : ℝ → ℝ} {X₁ : ℕ → ℝ → ℝ}
open Continuation.PairLimit
namespace Delayed
variable {G₀ : Velocity → Velocity} {P₃ Q₃ Y₀ A₃ α₃ σ₀ : ℝ}
open Sharp.Sobolev
open TopologicalSpace

open Continuation.PairLimit Continuation.Partial
open Real
variable {J₂ A₂ H₂ C₀ L₂ G₂ δ₁ δ₂ : ℝ}
variable {Y₂ P₂ R₂ : ℕ → ℝ}

theorem action_iff (hH : 0 < H) (i : ℕ) :
    action b γ u (s+lag H i) (s+H) ρ ≤ M + (2/A)*(i*log 2) ↔
      exp (action b γ u (s+lag H i) (s+H) ρ) * lag H i^(2/A) ≤ exp M * H^(2/A) := by
  have hh : log (lag H i) = log H - i*log 2 := by
    rw [lag,Real.log_mul hH.ne' (by positivity),Real.log_pow,Real.log_div one_ne_zero
      (by norm_num),log_one]
    ring
  rw [← Real.log_le_log_iff (mul_pos (exp_pos _) (Real.rpow_pos_of_pos (lag_pos hH i) _))
    (mul_pos (exp_pos _) (Real.rpow_pos_of_pos hH _)),Real.log_mul (exp_pos _).ne'
      (Real.rpow_pos_of_pos (lag_pos hH i) _).ne',Real.log_mul (exp_pos _).ne'
      (Real.rpow_pos_of_pos hH _).ne',log_exp,log_exp,
    Real.log_rpow (lag_pos hH i),Real.log_rpow hH,hh]
  constructor <;> intro h <;> linarith only [h]

/-- No contribution from the first lag is included in any tested integral. -/
theorem obstruction (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ H > (0:ℝ), ∀ M : ℝ, ∃ c > (0:ℝ), ∀ᶠ n in atTop,
        ∀ ρ ∈ Ioc 0 (c*lag H n^((-γ-2)⁻¹)), ∃ i ≤ n,
          M + (2/(-γ-2))*(i*log 2) < action b γ u (s+lag H i) (s+H) ρ := by
  obtain ⟨s,hs,hp,hh⟩ := schedules hl hf hb hν hγ hg hd hn
  refine ⟨s,hs,hp,fun H hH M => ?_⟩
  have ha : 0 < -γ-2 := by linarith only [S.below]
  obtain ⟨c,hc,h⟩ := (hh H hH).envelope hl hs.1.le hH ha (by ring)
    (show 0 < exp M * H^(2/(-γ-2)) by positivity)
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  intro ρ hρ
  by_contra! hw
  exact hn ρ hρ fun i hi => (action_iff hH i).mp (hw i hi)

theorem uniform (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : ∀ s ∈ singular u, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) →
      ∃ H > (0:ℝ), ∃ M : ℝ, ∀ c > (0:ℝ), ∃ᶠ n in atTop,
        ∃ ρ ∈ Ioc 0 (c*lag H n^((-γ-2)⁻¹)), ∀ i ≤ n,
          action b γ u (s+lag H i) (s+H) ρ ≤ M + (2/(-γ-2))*(i*log 2)) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  by_contra hn
  obtain ⟨s,hs,hp,hh⟩ := obstruction hl hf hb hν hγ hg hd hn
  obtain ⟨H,hH,M,hM⟩ := h s hs hp
  obtain ⟨c,hc,hc'⟩ := hh H hH M
  obtain ⟨n,⟨ρ,hρ,hw⟩,he⟩ := ((hM c hc).and_eventually hc').exists
  obtain ⟨i,hi,hx⟩ := he ρ hρ
  exact hx.not_ge (hw i hi)

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
