import FengWangKac.BoltzmannHessianPowers
import FengWangKac.BoltzmannHSUhExchange

/-! # Supercritical global chaos from a two-particle integral inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Fisher.Hessian
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation
open Appendix.Regularized Appendix.Regularized.Transport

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
variable {p' q' : ℝ} {ξ ξ' ξ₀ ξ₁ ζ₀ η₀ η₁ : Velocity} {i j₀ : Fin 3}
variable {flows : ℕ → ℝ → Velocity → ℝ} {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {E : Axes} {h₀ : coeff} {G₀ : Hess} {ℓ₀ : Covector}

/-- A sufficient inequality involving a single density and the original
two-particle collision law with a tilted angular kernel. -/
def Balance (b : Angular) (γ : ℝ) (hν : 0 < ν₀) (p K : ℝ) : Prop :=
  ∀ C a L, ∃ ε₀ > 0, ∀ ε, ∀ he : ε ∈ Ioc (0:ℝ) ε₀,
    ∀ f, Datum f C a L → ∀ (e : Velocity → Axes) (k : Velocity → coeff),
      Measurable e → Measurable k → (∀ v, Maximizer p (curvature f v) (e v) (k v)) →
      (∫ x, centerBalance p e k f x ∂(full (tilted b (π/2) hν he.1) γ).law)
        ≤ 2 * (K*(1 + total p f))

theorem datum (hf : LogSlice f c C a A L) (hs : ContDiff ℝ 2 f) : Datum f C a (2*L) := by
  have h := hf.logControl
  have hl := h.nonneg
  refine ⟨hf.density,hs,hf.bounds.upper_pos,hf.bounds.decay,by positivity,
    hf.bounds.upper,fun v => (h.first v).trans ?_,fun v => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (bracket_pos v).le
  rw [← norm_neg (fderiv ℝ (fderiv ℝ (logDensity f)) v)]
  exact curvature_le h v

theorem Balance.to_static {hbν : 0 < ν₀} (h : Balance b γ hbν p' K)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hp : 1 < p') (hp' : p' ≤ 2) :
    Static b γ hbν p' K := by
  intro c C a A L
  obtain ⟨ε₀,hε,hh⟩ := h C a (2*L)
  refine ⟨ε₀,hε,fun ε he f hf hs => ?_⟩
  have hd := datum hf hs
  exact production_of_center_balance hp hp' hd (tilt_folded hb.folded hbν he.1 _)
    (hb.tilted_cutoff he.1) hγ (hh ε he f hd)

theorem of_balance (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hs : γ + ν₀ < -2) (hp : -(γ+ν₀) < 2*p') (hp' : p' ≤ 2)
    (hK : 0 ≤ K) (h : Balance b γ hb.exponent.1 p' K) :
    ∃ u, GlobalClassical b γ u ∧
      Continuation.Conclusions b γ f C a L u (particles hf.slice hb.folded hγ) :=
  of_production hf hb hγ hg hd hs hp hp' hK (h.to_static hb hγ (by linarith) hp')

end Fisher.Hessian
end FengWangKac.Boltzmann
