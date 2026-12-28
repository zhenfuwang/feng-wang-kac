import FengWangKac.BoltzmannFisherSample

/-! # Identification of the gain and loss derivatives with the transported pair response -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}

theorem score_apply (hf : Datum f C a L) (v ξ : Velocity) :
    ⟪logGradient f v,ξ⟫_ℝ = Regularized.slope f v ξ := by
  have h : Weight f _ C a _ := ⟨hf.slice.bounds,hf.smooth⟩
  rw [h.score]
  exact representative_eval _ _

theorem hit_product (hf : PositiveDensity f) (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    product f f (after (hit v x₃ θ)) = f v * ratio f v x₃ θ := by
  rw [hit_after v hx,product,ratio,Transport.gainRatio]
  field_simp [(hf.pos v).ne']

theorem hit_change (hf : PositiveDensity f) (v : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    massChange f (hit v x₃ θ) = scattering f θ (node v x₃) := by
  rw [massChange,hit_product hf v hx,hit_before,scattering_at hf.pos,defect,mul_sub,product]

theorem hit_gain (hf : Datum f C a L) (v ξ : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    let p := before (hit v x₃ θ)
    let q := after (hit v x₃ θ)
    ⟪parallel f q + carry (incoming q) (incoming p) (difference f q),ξ⟫_ℝ =
      2*gainOne f v x₃ θ ξ := by
  dsimp only
  rw [inner_add_left,carry_adjoint,hit_carry v ξ hx,hit_after v hx,parallel,difference,
    inner_add_left,inner_sub_left]
  simp only [gainOne,slopeGain,pairSlope,leftJet,rightJet,map_smul,map_add,map_sub,
    smul_eq_mul,score_apply hf]
  ring

theorem hit_derivative (hf : Datum f C a L) (γ : ℝ) (v ξ : Velocity) (hx : 0 < x₃.1) (θ : ℝ) :
    let x := hit v x₃ θ
    ⟪response γ f (before x) (after x),ξ⟫_ℝ = moving (scattering f θ) γ ξ (node v x₃) := by
  dsimp only
  rw [response,inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,hit_gain hf v ξ hx,hit_incoming v hx,hit_speed v hx,
    hit_product hf.density v hx,hit_before,moving_node _ _ _ _ hx,
    scattering_first hf.smooth hf.density.pos v ξ θ hx,scattering_at hf.density.pos,defect,
    radialOne,real_inner_comm ξ (ray x₃.2),product]
  simp only [score_apply hf]
  ring

end Fisher

end FengWangKac.Boltzmann
