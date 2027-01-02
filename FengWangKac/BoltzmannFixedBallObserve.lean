import FengWangKac.BoltzmannFixedBallDetector

/-! # A common time distribution test for observable local concentrations -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
namespace FixedBall
open Fisher.LocalCap
open LocalMass.Interior CriticalBand CapMass
open RibbonPatch (Wide wide_scales plate)
open Partial Relaxation
variable {Y₁ η₁ D₁ D₂ N₁ N₂ P₂ X₂ W₂ U₂ μ₂ q₁ q₂ s₁ s₂ r₂ r₃ a₂ a₃ b₁' c₁ c₂ e₂ e₄ : ℝ}
variable {Ω : Set Velocity} {e₁' e₂' : Direction} {I₁ I₂ : Set ℝ} {S₁ : Set Direction}
variable {B₁ M₁ M₀ a₁ C₁ Z₁ W₀ W₁ b₂ k₂ K₁ H₅ τ₁ : ℝ} {n₂ n₃ k' : ℕ}
variable {O : Orthogonal} {ζ σ' σ₁' σ₂' : Direction} {o z' : Velocity}
local notation "spd" => Boltzmann.speed
open MixedDensity FisherRate RibbonPatch Superlevel
open RadialPressure (MassTest)
open MassWindows
open CriticalBand.Adaptive (Growth)
open LocalFisher LossWindow Appendix.Regularized

variable {F F' : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop}

def times (F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop)
    (u : ℝ → Velocity → ℝ) (s T R A : ℝ) (x : Velocity) :=
  {t ∈ Ioo s T | F (u t) x R A}

def Observe (F : (Velocity → ℝ) → Velocity → ℝ → ℝ → Prop)
    (u : ℝ → Velocity → ℝ) (T ν : ℝ) :=
  ∃ s ∈ Ico (0:ℝ) T, ∃ a > (0:ℝ), ∀ ε > (0:ℝ), ∃ᶠ A in atTop,
    ∀ R ∈ Ioc (0:ℝ) a, ∀ x : Velocity,
      A*width R*volume.real (times F u s T R A x) ≤ ε*R^ν

theorem Observe.weaken (h : Observe F u T ν)
    (h₀ : ∀ t ≥ (0:ℝ), ∀ R > (0:ℝ), ∀ x A, F' (u t) x R A → F (u t) x R A) :
    Observe F' u T ν := by
  obtain ⟨s,hs,a,ha,h⟩ := h
  refine ⟨s,hs,a,ha,fun ε hε => ?_⟩
  refine ((h ε hε).and_eventually (eventually_ge_atTop (0:ℝ))).mono ?_
  rintro A ⟨hA,hA'⟩ R hr x
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_
    (measure_ne_top_of_subset (s:=Ioo s T) ?_ measure_Ioo_lt_top.ne))
    (mul_nonneg hA' (zero_le_one.trans (width_one _)))) (hA _ hr x)
  · exact fun z hz => ⟨hz.1,h₀ z (hs.1.trans hz.1.1.le) R hr.1 x A hz.2⟩
  exact fun _ hz => hz.1

theorem split_any (hB : 1 ≤ B) (hr : 0 < r) :
    width r ≤ width B * width (B*r) := by
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have ha := one_pos.trans_le hB
  have h : |Real.log r| ≤ |Real.log B| + |Real.log (B*r)| := by
    rw [Real.log_mul ha.ne' hr.ne',← abs_neg (Real.log B)]
    exact (le_of_eq (congrArg (fun x : ℝ => |x|) (show Real.log r =
      -Real.log B+(Real.log B+Real.log r) by ring))).trans (abs_add_le _ _)
  have hi := div_le_div_of_nonneg_right h hl.le
  rw [add_div] at hi
  unfold width
  linarith only [hi,mul_nonneg (div_nonneg (abs_nonneg (Real.log B)) hl.le)
    (div_nonneg (abs_nonneg (Real.log (B*r))) hl.le)]

end FixedBall
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
