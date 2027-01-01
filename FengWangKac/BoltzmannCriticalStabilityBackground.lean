import FengWangKac.BoltzmannCriticalStabilityBootstrap
import FengWangKac.BoltzmannElasticFloorThermal

/-! # Uniform control of large radii and occupied sets near a regular solution -/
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
namespace CriticalStability
open LogMorrey
open Frozen.Portion
open LocalMass.Interior
variable {B₁ M₁ M₀ a₁ c₁ C₁ Z₁ W₀ W₁ b₂ k₂ N₁ K₁ H₅ τ₁ D₂ : ℝ} {q₀ : ℝ → Velocity → ℝ} {n₂ n₃ k' : ℕ}
open Relaxation
variable {N₂ N₃ U₂ δ₂ ε₂ ε₃ a₂ ι₀ ℓ₂ : ℝ} {n₄ n₅ : ℕ}
open Partial Partial.Smoothing
variable {q₁ : ℝ → Velocity → ℝ} {U₁ ε₁ c₂ C₂ a₃ L₂ V₁ δ₃ : ℝ}

open CapMass

def largeCost (Y : ℝ) := π*4/3*Y + 1

theorem large_one (hY : 0 < Y) : 1 ≤ largeCost Y :=
  le_add_of_nonneg_left (by positivity)

theorem large_growth (hf : Density f) (hg : Integrable g) (hh : ∀ v, g v ≤ Y) (ha : 0 < a)
    (hd : velocityL1 f g ≤ a^(3:ℝ)) :
    CapMass.Growth f a (largeCost Y) 3 := by
  intro r hr hra _
  refine peak_le fun x => (sample_ball hf hr x).trans ?_
  let E := closedBall x r
  have h₁ : IntegrableOn (fun _ => Y) E :=
    integrableOn_const measure_closedBall_lt_top.ne
  have h₂ := (hf.integrable.sub' hg).abs
  have h₃ : (∫ v in E, f v) ≤ ∫ v in E, Y + |f v - g v| := by
    refine integral_mono hf.integrable.integrableOn (h₁.add h₂.integrableOn) fun v => ?_
    have hb := hh v
    change f v ≤ Y + |f v-g v|
    linarith only [hb,le_abs_self (f v-g v)]
  refine h₃.trans ?_
  rw [integral_add h₁ h₂.integrableOn,setIntegral_const,smul_eq_mul,largeCost,add_mul,one_mul]
  apply add_le_add
  · unfold E
    rw [volume_velocity_ball _ hr.le,Real.rpow_ofNat]
    exact le_of_eq (by ring)
  exact (setIntegral_le_integral h₂ (ae_of_all _ fun _ => abs_nonneg _)).trans
    (hd.trans (Real.rpow_le_rpow ha.le hra (by norm_num)))

def Tracks (q : ℝ → Velocity → ℝ) (U c₀ : ℝ) : Prop :=
  ∀ ⦃a : ℝ⦄, 0 < a → ∃ δ > (0:ℝ), ∀ ⦃t : ℝ⦄ ⦃f : Velocity → ℝ⦄, 0 ≤ t →
    Density f → velocityL1 f (q t) ≤ δ → Background f a U c₀

theorem tracking (hq : LongTime.Regular b γ q₀) (hF : UniformFloor q₀) (hB : Late.Bounded q₀) :
    ∃ U ≥ (1:ℝ), ∃ c₀ > (0:ℝ), Tracks q₀ U c₀ := by
  obtain ⟨c,A,hc⟩ := hF
  obtain ⟨Y,hY,hb⟩ := hB
  have hp := (hc 0 le_rfl).amplitude
  have ha := (hc 0 le_rfl).exponent
  let c₀ := c * exp (-A*10^2) / 2
  have h₀ : 0 < c₀ := by unfold c₀; positivity
  refine ⟨_,large_one hY,c₀,h₀,fun a h => ?_⟩
  refine ⟨min (c₀*(π*4/3*(1/2:ℝ)^3/2)) (a^(3:ℝ)),by positivity,?_⟩
  intro t f ht hf hd
  have hi := (hq.density ht).integrable
  refine ⟨occupied hf hi h₀ ?_ (hd.trans (min_le_left _ _)),
    large_growth hf hi (hb _ ht) h (hd.trans (min_le_right _ _))⟩
  intro v hv
  refine le_trans ?_ ((hc t ht).lower v)
  rw [show 2*c₀ = c * exp (-A*10^2) by unfold c₀; ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg v) hv 2) (neg_nonpos.mpr ha.le))) hp.le

end CriticalStability
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
