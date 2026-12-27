import FengWangKac.BoltzmannPacketExpansion

/-! # The weak very soft collision operator and its quadratic cancellation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Packets
open Matching
variable {j₀ k₀ : ℕ} {ε₀ δ₀ : ℝ}
open InformationTheory
variable {π₁ : ℕ → ℝ → Measure Velocity} {X : ∀ n, 2 ≤ n → ℝ → State n}
variable {U₁ U₂ : Set ℝ} {S₁ S₂ : Set Direction}
variable {μ₁ μ₂ μ₃ μ₄ : Measure Velocity} {G₁ G₂ : Pair → ℝ} {A₀ : ℝ}

def variation (b : Angular) (γ : ℝ) (ψ : Velocity → ℝ) (p : Pair) :=
  speed p ^ γ * weakPair b ψ p

theorem mirror_neg (e σ : Direction) : mirror (-e) (-σ) = -mirror e σ := by
  apply Subtype.ext
  have hh : dot (-e) (-σ) = dot e σ := by
    change ⟪-(e:Velocity),-(σ:Velocity)⟫_ℝ = _
    rw [inner_neg_left,inner_neg_right,neg_neg]
    rfl
  change (mirror (-e) (-σ) : Velocity) = -(mirror e σ : Velocity)
  rw [mirror_vec,mirror_vec,hh,show ((-e:Direction):Velocity) = -(e:Velocity) from rfl,
    show ((-σ:Direction):Velocity) = -(σ:Velocity) from rfl,smul_neg]
  abel

theorem weakAngle_exchange (hp : speed p ≠ 0) (b : Angular) (ψ : Velocity → ℝ) (σ : Direction) :
    weakAngle b ψ p.swap (-σ) = weakAngle b ψ p σ := by
  have he : dot (incoming p.swap) (-σ) = dot (incoming p) σ := cosine_swap hp σ
  have hx (p : Pair) : Boltzmann.pairSum ψ p.swap = Boltzmann.pairSum ψ p :=
    add_comm _ _
  rw [weakAngle,weakAngle,he,mirrorSum,mirrorSum,incoming_swap hp,mirror_neg,outgoing_swap,
    outgoing_swap,hx,hx,hx]

theorem variation_symmetric (b : Angular) (γ : ℝ) (ψ : Velocity → ℝ) (p : Pair) :
    variation b γ ψ p.swap = variation b γ ψ p := by
  by_cases hp : speed p = 0
  · have hh : p.1 = p.2 := sub_eq_zero.mp (norm_eq_zero.mp hp)
    rw [show p.swap = p from Prod.ext hh.symm hh]
  rw [variation,variation,speed_swap,weakPair,weakPair,
    ← (turn_preserving (LinearIsometryEquiv.neg ℝ)).integral_comp' (weakAngle b ψ p.swap)]
  congr 2
  exact integral_congr_ae (ae_of_all _ (weakAngle_exchange hp b ψ))

theorem variation_meas (b : Angular) (γ : ℝ) (hc : Continuous ψ) :
    Measurable (variation b γ ψ) :=
  (continuous_speed.measurable.pow_const _).mul (weakPair_measurable b hc)

theorem variation_norm (hb : b.Folded) (γ : ℝ) (hd : ContDiff ℝ 2 ψ)
    (hc : Curvature ψ A) (p : Pair) :
    ‖variation b γ ψ p‖ ≤ A*b.betaTwo*radialFactor γ (speed p) := by
  have hp := speed_nonneg p
  have hA := (norm_nonneg (fderiv ℝ (fderiv ℝ ψ) 0)).trans (hc 0)
  have h₂ := b.second_pos
  have he := (norm_integral_le_integral_norm (weakAngle b ψ p)).trans
    (integral_mono (hc.angle_integrable hd hb p).norm
      ((b.second_integrable (incoming p)).const_mul (3*A*speed p^2)) (hc.weakAngle hd hb p))
  rw [integral_const_mul,b.second_integral] at he
  rw [variation,norm_mul,weakPair,norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4),
    Real.norm_of_nonneg (rpow_nonneg hp γ),radialFactor]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 1/4))
    (rpow_nonneg hp γ)).trans ?_
  linarith only [show 0 ≤ speed p^γ * A * speed p^2 * b.betaTwo by positivity]

end Packets

end FengWangKac.Boltzmann
