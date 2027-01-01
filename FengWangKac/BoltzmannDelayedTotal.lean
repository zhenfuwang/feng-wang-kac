import FengWangKac.BoltzmannDelayedGap

/-! # A single scalar test for time-uniform entropic chaos at a potential first loss -/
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

theorem total_nonneg (hH : 0 < H) (hc : 0 < c) :
    0 ≤ total b γ A u s H c :=
  mul_nonneg (Real.rpow_nonneg hc.le _) (tsum_nonneg fun _ => (response_pos hH _).le)

/-- Failure requires a strictly positive lower bound uniform over all
multipliers. Each individual series is convergent by response_sum. -/
theorem total_obstruction (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hn : ¬ UniformChaos (particles hf.slice hb.folded hγ) u) :
    ∃ s ∈ singular u,
      (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) ∧
      ∀ H > (0:ℝ), ∃ η > (0:ℝ), ∀ c > (0:ℝ), η < total b γ (-γ-2) u s H c := by
  obtain ⟨s,hs,hp,hh⟩ := branch hl hf hb hν hγ hg hd hn
  refine ⟨s,hs,hp,fun H hH => ?_⟩
  obtain ⟨T,hT,I,U,B,hz,hx⟩ := hh (s+H) (lt_add_of_pos_right _ hH)
  have h₀ := error_nn hl I
  refine ⟨mixtureGap B u T/2/(error b f γ I+1),by positivity,fun c hc => ?_⟩
  have hi := gap_series hl hs.1.le (show 0 < -γ-2 by linarith only [S.below])
    (by ring) hH hc B hz (Ioo_subset_Icc_self hT)
  rw [div_lt_iff₀' (by positivity : 0 < error b f γ I+1)]
  exact ((half_lt_self hx).trans_le hi).trans_le (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (total_nonneg hH hc))

theorem total_chaos (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (h : ∀ s ∈ singular u, (∀ r ∈ Icc 0 s, CompactChaos.Point (particles hf.slice hb.folded hγ) u r) →
      ∃ H > (0:ℝ), ∀ ε > (0:ℝ), ∃ c > (0:ℝ), total b γ (-γ-2) u s H c ≤ ε) :
    UniformChaos (particles hf.slice hb.folded hγ) u := by
  by_contra hn
  obtain ⟨s,hs,hp,hh⟩ := total_obstruction hl hf hb hν hγ hg hd hn
  obtain ⟨H,hH,h₁⟩ := h s hs hp
  obtain ⟨η,hη,h₂⟩ := hh H hH
  obtain ⟨c,hc,h₃⟩ := h₁ η hη
  exact (h₂ c hc).not_ge h₃

end Delayed
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
