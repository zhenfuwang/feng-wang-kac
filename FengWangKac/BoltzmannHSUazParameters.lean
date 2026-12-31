import FengWangKac.BoltzmannHSUayLoss

/-! # Admissible simultaneous regularization of all three comparison parameters -/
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

structure Parameters (γ κ : ℝ) (n : ℕ) where
  J : ℝ
  ε : ℝ
  M : ℝ
  τ : ℝ
  δ : ℝ
  tame : Tame n J
  capPos : 0 < M
  widthPos : 0 < τ
  affordable : Affordable n γ δ ε (2*M+1) J
  lower : Affordable n κ δ ε (2*M+1) J

def Parameters.smoother (P : Parameters γ κ n) := kernel (n+1) P.δ

theorem Parameters.radius (P : Parameters γ κ n) : 0 < P.δ :=
  P.affordable.positive

theorem Parameters.smoothing (P : Parameters γ κ n) :
    Smoothing P.smoother (scale (n+1) P.δ) 1 :=
  smoothing_kernel _ P.radius

theorem Parameters.localizer (P : Parameters γ κ n) :
    ∃ K, Localizer P.smoother K (scale (n+1) P.δ) :=
  kernel_localizer _ P.radius

theorem parameters (hκ : VerySoft κ) (h₀ : κ < γ) :
    ∃ n : ℕ, ∃ P : ℕ → Parameters γ κ n,
      Tendsto (fun j => (P j).M) atTop atTop ∧
      Tendsto (fun j => (P j).τ) atTop (𝓝 0) ∧
      Tendsto (fun j => (P j).δ) atTop (𝓝 0) := by
  let ε := (κ+3)/2
  have he : 0 < ε := by unfold ε; linarith [hκ.1]
  obtain ⟨n,hn⟩ := exists_nat_gt (3/ε)
  have hn' : 3 ≤ ε*((n:ℝ)+1) := by
    have hx := (div_lt_iff₀ he).mp hn
    nlinarith
  obtain ⟨J,hJ⟩ := tame_exists n
  have hx (j : ℕ) : ∃ P : Parameters γ κ n,
      P.M = (j:ℝ)+1 ∧ P.τ = fraction j ∧ P.δ ≤ fraction j := by
    let M := (j:ℝ)+1
    have h₁ := affordable hn' he (by unfold ε; linarith [hκ.1] : ε < κ+3) (2*M+1) J
    have h₂ := affordable hn' he (by unfold ε; linarith [hκ.1] : ε < γ+3) (2*M+1) J
    obtain ⟨δ,⟨hδ,hδ'⟩,hδ₁⟩ := ((h₂.and h₁).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (fraction_range j).1) :
        ∀ᶠ x in 𝓝[>] (0:ℝ), x < fraction j)).exists
    exact ⟨⟨J,ε,M,fraction j,δ,hJ,by unfold M; positivity,(fraction_range j).1,hδ,hδ'⟩,
      rfl,rfl,hδ₁.le⟩
  choose P hp hq hr using hx
  refine ⟨n,P,?_,?_,squeeze_zero (fun j => (P j).radius.le) hr fraction_limit⟩
  · simp only [hp]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  simp only [hq]
  exact fraction_limit

end FengWangKac.Boltzmann.Continuation.Viscosity.Comparison
