import FengWangKac.BoltzmannContinuationGlobal
import FengWangKac.BoltzmannFisherRegularRates
import FengWangKac.BoltzmannISVExistence

/-! # Global very soft particle estimates directly from subcritical initial data -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}

structure Conclusions (b : Angular) (γ : ℝ) (f : Velocity → ℝ) (C a L : ℝ)
    (u : ℝ → Velocity → ℝ) (Z : ∀ n, ℝ → State n) : Prop where
  initial : u 0 = f
  solution : GlobalLog b γ u (L+1)
  unique : ∀ q, q 0 = f → (∀ T > 0, Interior b γ q T) → EqOn q u (Ici 0)
  estimates : GlobalRates b γ u C a Z
  fisher : AntitoneOn (fun t => Fisher.information (u t)) (Ici 0)
  short : ∀ c A, TwoGaussians f c C a A → A < 2*a → ∀ T > 0, ∃ τ ∈ Ioc 0 T, ∃ R > 0,
    ∀ n, 2 ≤ n → FiniteRate (Z n) u τ (R/n)
  entropy : Relaxes u (equilibriumDensity f)
  weighted : Tendsto (fun t => weightedDistance (u t) (equilibriumDensity f)) atTop (𝓝 0)
  average : WeightedAverage u (equilibriumDensity f)
  lower : UniformFloor u
  chaos : UniformChaos Z u

theorem reference (hu : GlobalLog b γ u (L+1)) (hi : u 0 = f) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ) :
    Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  subst f
  obtain ⟨he,hr,hw,ha,hl,hc⟩ := Fisher.regular_uniform hu.regular hf.slice hb hγ hg hd
  exact ⟨rfl,hu,fun _ hi hq => hu.unique hb.folded hγ hi hq,he,
    Fisher.regular_global hu.regular hb hγ hg hd,
    fun _ _ hg ha _ hT => ISV.initial_rate hu.regular hf hb hγ hg ha hT,hr,hw,ha,hl,hc⟩

/-- No continuum solution, smoothing theorem or relaxation estimate is an input. -/
theorem subcritical (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : -2 < γ + ν₀) :
    ∃ u, Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) := by
  obtain ⟨u,hi,hu⟩ := global hf hb hγ hg hd hs
  exact ⟨u,reference hu hi hf hb hγ hg hd⟩

end Continuation

end FengWangKac.Boltzmann
