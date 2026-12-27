import FengWangKac.BoltzmannTiltCoupled

/-! # Integrating the transported bounds with the same angular error -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology ENNReal

namespace FengWangKac.Boltzmann

namespace Matching

variable {n : ℕ} {i j k l : Fin n}
variable {I J : Finset (Fin n)} {M M' : Finset (Fin n × Fin n)} {e e' : Fin n × Fin n}
variable {w v : Fin n × Fin n → ℝ} {p q r s t a b c C R D K L B : ℝ}
open Finset
variable {N m h₀ : ℕ} {u f g : Velocity → ℝ} {T H P Q : Pair → ℝ}
variable {X Y : Configuration n} {x y z : Velocity} {μ : Measure Velocity}
variable {M₀ d δ a₀ A τ ε B₀ : ℝ}
open Sums Sharp.Rosenthal
variable {M d₀ B₁ θ : ℝ} {F G : Configuration n → ℝ}

namespace Tilt
open Uniformization
variable {W W' W₀ : Rate} {γ ν₀ L₀ L₁ L₂ R₀ C₀ A₀ T₀ : ℝ} {β : ℝ → ℝ}
variable {V : Configuration n} {S : Set (Configuration n)}
variable {p₀ : Pair} {σ ω : Direction} {x₀ : State n}
variable {p₁ p₂ : Pair} {v₀ v₁ v₂ w₀ w₁ w₂ : Velocity} {b₀ : Angular}
variable {a₁ a₂ a₃ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ : ℝ}
open scoped InnerProductSpace NNReal
variable {φ ψ : ℝ → Configuration n → ℝ} {z₀ : State n} {Φ Ψ : Configuration n → ℝ}
variable {u₀ : ℝ → Velocity → ℝ} {a₄ a₅ c₄ c₅ L₃ L₄ C₁ C₂ : ℝ}

theorem coupled_integrals (hb : PowerAngles b₀ β ν₀ θ L₀ L₁) (hγ : VerySoft γ)
    (hf : LogSlice f c C a A L) (ht : Test f)
    (hR : 1 ≤ R) (hp : pairSize (x,y) ≤ R^2) (hq : pairSize (x,z) ≤ R^2) :
    let W := retained b₀ γ
    let G (p : Pair) (σ : Direction) := W (p,σ) * gainRatio f (p,σ)
    let H := variationFactor L R ‖z-y‖
    let E := cushion b₀ L ‖z-y‖
    (∫ σ, G (x,y) σ ∂surface) ≤ H * ((∫ σ, G (x,z) σ ∂surface) + E) ∧
      W.pair.frequency (x,z) ≤ H * (W.pair.frequency (x,y) + E) := by
  intro W G H E
  obtain ⟨U,hU,hu⟩ := near_collision x y z
  have hw := retained_clock hb hγ
  have hm := turn_preserving U
  have hc (σ : Direction) : cosine (x,z) (turn U σ) = cosine (x,y) σ := dot_turn U hU σ
  let J (σ : Direction) := diagonalFactor L*‖z-y‖*powerWeight b₀ 2 (dot (incoming (x,y)) σ)
  have hi : Integrable J surface :=
    (hb.power_integrable hb.exponent.2 _).const_mul _
  have he : E = ∫ σ, J σ ∂surface := by
    unfold J E cushion
    rw [integral_const_mul,angleMoment_eq]
  constructor
  · have hj : Integrable (fun σ => G (x,z) (turn U σ)) surface :=
      (hm.integrable_comp_emb (turn U).measurableEmbedding).mpr (gain_finite hw ht _)
    rw [he,← hm.integral_comp' (G (x,z)),← integral_add hj hi,← integral_const_mul]
    exact integral_mono (gain_finite hw ht _) ((hj.add'' hi).const_mul H)
      (fun σ => coupled_gain hf hγ b₀ hR hp hq (hc σ) (hu σ).1 (hu σ).2)
  let F (p : Pair) (σ : Direction) := W (p,σ)
  have hj : Integrable (F (x,z) ∘ turn U) surface :=
    (hm.integrable_comp_emb (turn U).measurableEmbedding).mpr (hw.bounded.integrable _)
  have hk : Integrable (F (x,y)) surface := hw.bounded.integrable _
  change (∫ σ, F (x,z) σ ∂surface) ≤ H*((∫ σ, F (x,y) σ ∂surface)+E)
  rw [he,← hm.integral_comp' (F (x,z)),← integral_add hk hi,← integral_const_mul]
  exact integral_mono hj ((hk.add'' hi).const_mul H)
    (fun σ => coupled_frequency hγ b₀ hf.logControl.nonneg hR (hc σ))

end Tilt

end Matching

end FengWangKac.Boltzmann
