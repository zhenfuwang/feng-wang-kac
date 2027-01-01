import FengWangKac.BoltzmannSharpTransferFlat

/-! # Uniform marginal envelopes on bounded time intervals -/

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
namespace SharpTransfer
variable {D₂ P₂ r₂' r₃' X₀ γ₀ α₀ A₂ Y₀ D₃ : ℝ}

open Renewal Renewal.Sampling EntropySupport
variable {Z₀ : ∀ n, ℝ → State n} {P₂' : ℝ → Prop} {F₂' : ℝ → ℝ → ℝ}

theorem compact_bound (hz : Chain b γ f I Z₀) (hm : Integrable (fun v => ‖v‖^2*f v))
    (hd : ∀ t, 0 ≤ t → Density (u t))
    (hp : ∀ φ U, Marginal.Limit Z₀ φ U → ∀ s, 0 ≤ s → P₂' s → ∀ t, s ≤ t →
      Marginal.variation (U k t) (tensorDensity (u t)) ≤ F₂' s t)
    (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s, 0 ≤ s → P₂' s → ∀ t ∈ Icc s T,
      Marginal.variation (block Z₀ k N t) (tensorDensity (u t)) < F₂' s t + ε := by
  by_contra hf
  obtain ⟨ψ,hψ,hb⟩ := extraction_of_frequently_atTop (not_eventually.mp hf)
  obtain ⟨φ,hφ,U,hu⟩ := hz.compact hm hψ
  obtain ⟨j,hj,hj'⟩ := ((hu.uniform k T ε hε).and (large hu.strict k)).exists
  refine hb (φ j) ?_
  intro s hs he t ht
  have ht' := hs.trans ht.1
  have h₁ := (hz.member hj'.1 (Nat.le_of_succ_le hj'.2) ht').integrable
  have h₂ := hu.integrable k t ht'
  have h₃ := tensorDensity_integrable (N := k) (hd _ ht').integrable
  refine lt_of_le_of_lt ?_ (add_lt_add_of_le_of_lt (hp _ _ hu _ hs he t ht.1)
    (hj t ⟨ht',ht.2⟩))
  simp only [Function.comp_apply] at h₁ ⊢
  rw [add_comm,← Marginal.dist_embed h₁ h₂,← Marginal.dist_embed h₂ h₃,
    ← Marginal.dist_embed h₁ h₃]
  exact dist_triangle _ _ _

theorem particles_compact (hl : S.Limit φ u) (hf : Appendix.Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hν : ν₀ < 1) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (ha : 0 < A) (he : γ+2 = -A) (hn : growth b γ f ≤ (n:ℝ)/2)
    (k : ℕ) (T : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ s, 0 ≤ s → WeakPairConvergence (particles hf.slice hb.folded hγ) u s →
      ∀ t ∈ Icc s T, Marginal.variation
        (block (particles hf.slice hb.folded hγ) k N t) (tensorDensity (u t)) <
          k * price b f n * (t-s)^(2/A) + ε := by
  have hz := chain hf.slice hb hν hγ hg hd
  refine compact_bound hz (datum_energy hf) hl.density ?_ T hε
  intro ψ U hu s hs hp t ht
  obtain ⟨B⟩ := build_mixture (hu.hierarchy hz) (first_of_power hb hν)
    S.soft S.base (fun _ hc => hc.deFinetti)
  exact flat hl hz.first ha he hn B hs (weak_factors hl hf hb hν hγ hg hd hs hp _ _ hu) ht k

end SharpTransfer
end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
