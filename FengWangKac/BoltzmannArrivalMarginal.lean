import FengWangKac.BoltzmannArrivalContact
import FengWangKac.BoltzmannStaticPoint

/-! # Right contact for the full sequence at a fixed time of weak convergence -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ H I : ℝ}
variable {f g h ψ ϕ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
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
namespace Arrival
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}
open Superlevel
variable {r d₁ d₂ L₀ T₀ N₀ X₂ Z₂ A₃ : ℝ}

open EntropySupport Renewal.Sampling

theorem weak_contact (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : 0 < A) (he : γ+2 = -A) (hs : 0 ≤ s) (hw : WeakPairConvergence (particles hf.slice hb.folded hγ) u s)
    (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ t ∈ Icc s (s+δ), ∀ σ U,
      Marginal.Limit (particles hf.slice hb.folded hγ) σ U →
      ∀ A₀ : Mixture b γ f (√(Fisher.information f)) U, mixtureGap A₀ u t ≤ ε*(t-s)^(2/A) := by
  obtain ⟨δ,hδ,h⟩ := contact hl hs ha he (√(Fisher.information f)) hε
  refine ⟨δ/2,half_pos hδ,fun t ht σ U hu A₀ => ?_⟩
  have hz := mixture_zero hl (first_of_power hb hν) hs A₀
    (weak_factors hl hf hb hν hγ hg hd hs hw σ U hu)
  rcases ht.1.eq_or_lt with rfl|hp
  · rw [hz]
    have h₀ : 0 ≤ s-s := by linarith
    positivity
  have hh := h t ⟨hp,by linarith [ht.2]⟩ U A₀
  rwa [hz,mul_zero,zero_add] at hh

theorem marginals (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : 0 < A) (he : γ+2 = -A) (hs : 0 ≤ s) (hw : WeakPairConvergence (particles hf.slice hb.folded hγ) u s)
    (hk : 0 < k) (hη : 0 < η) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Icc s (s+δ), marginalDistance (particles hf.slice hb.folded hγ) u k n t <
        η*(t-s)^(2/A) + ε := by
  obtain ⟨δ,hδ,h⟩ := weak_contact hl hf hb hν hγ hg hd ha he hs hw
    (show 0 < η/(2*k) by positivity)
  have hz := chain hf.slice hb hν hγ hg hd
  refine ⟨δ,hδ,fun ε hε => ?_⟩
  have hc : ∀ᶠ n in atTop, ∀ s', 0 ≤ s' → s' = s → ∀ t ∈ Icc s' (s+δ),
      Marginal.variation (block (particles hf.slice hb.folded hγ) k n t) (tensorDensity (u t)) <
        (if t ≤ s+δ then η*(t-s)^(2/A) else 2*k) + ε := by
    refine SharpTransfer.compact_bound hz (datum_energy hf) hl.density ?_ _ hε
    intro σ U hu s' _ hs' t ht
    subst s'
    obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
      S.soft S.base (fun _ hx => hx.deFinetti)
    have ht' := hs.trans ht
    have hx := SharpTransfer.mixture_distance (B.mix t) (hl.density _ ht') k
    simp only [max_eq_right ht'] at hx
    refine le_trans ((integral_congr_ae (ae_of_all _ fun V => abs_sub_comm (U k t V)
      (tensorDensity (u t) V))).trans_le hx) ?_
    split
    · rename_i hu'
      exact (mul_le_mul_of_nonneg_left (h t ⟨ht,hu'⟩ σ U hu B)
        (show (0:ℝ) ≤ 2*k by positivity)).trans_eq (by field_simp)
    exact mul_le_of_le_one_right (by positivity) (B.gap_range hl ht').2
  filter_upwards [hc,eventually_ge_atTop k] with n hn hkn t ht
  simpa only [marginalDistance,block,dif_pos hkn,Marginal.variation,if_pos ht.2] using hn s hs rfl t ht

end Arrival
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
