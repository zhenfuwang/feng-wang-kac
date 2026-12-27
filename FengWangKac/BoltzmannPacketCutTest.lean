import FengWangKac.BoltzmannPacketTheorem
import FengWangKac.BoltzmannCubicRate

/-! # The symmetrized weak observable for an angular and radial cutoff -/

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
variable {curve : ℝ → Measure Velocity}

def cutVariation (b : Angular) (γ ε : ℝ) (ψ : Velocity → ℝ) (p : Pair) :=
  if ε ≤ speed p then variation (angleCut b ε) γ ψ p else 0

theorem cutVariation_meas (b : Angular) (γ ε : ℝ) (hc : Continuous ψ) :
    Measurable (cutVariation b γ ε ψ) :=
  Measurable.ite (measurableSet_le measurable_const continuous_speed.measurable)
    (variation_meas _ _ hc) measurable_const

theorem cutVariation_generator (he : GoodCut b ε) (hγ : VerySoft γ)
    (hc : Continuous ψ) (p : Pair) :
    cutVariation b γ ε ψ p =
      (1/2:ℝ) * (cutoff b γ ε).pair.generator (pairSum ψ) p := by
  have hw := he.part hγ
  have hu : Continuous (pairSum ψ) := (hc.comp continuous_fst).add (hc.comp continuous_snd)
  rw [pair_mirror_identity hw.axial (hw.bounded.integrable p) hu,cutVariation]
  have hg : ¬0 ≤ γ := by linarith only [hγ.2]
  split_ifs with hr
  · have hs := he.range.1.trans_le hr
    have hh (σ : Direction) :
        cutoff b γ ε (p,σ) = speed p ^ γ * angleCut b ε (dot (incoming p) σ) := by
      rw [cutoff_eq,full_eq hs.ne',angleCut_eq he.positive]
      simp only [truncatedAngle,cosine,dot,hr,or_true,and_true,mul_ite,mul_zero]
    simp_rw [hh,mul_assoc,integral_const_mul]
    rw [variation,weakPair]
    unfold weakAngle
    ring
  · have hh (σ : Direction) : cutoff b γ ε (p,σ) = 0 := by simp [cutoff_eq,hg,hr]
    simp [hh]

theorem cutoff_weak_test (he : GoodCut b ε) (hγ : VerySoft γ) (hf : PositiveDensity f)
    (hc : Continuous ψ) (hu : ∀ v, ‖ψ v‖ ≤ B) :
    (∫ v, ψ v * Q (cutoff b γ ε) f f v) =
      meanPair (cutVariation b γ ε ψ) (velocityLaw f) (velocityLaw f) := by
  let W := cutoff b γ ε
  obtain ⟨hi,hq⟩ := Q_weak (he.part hγ).bounded hf.integrable hc.measurable hu
  have eq : (fun z : Event => product f f (before z) * collisionChange ψ z) =
      fun z => product f f z.1 * W.pair.move (pairSum ψ) z := by
    funext z
    rw [Jump.move,Rate.pair_target]
    simp only [collisionChange,before,after,pairSum,sub_add_eq_sub_sub]
  rw [eq] at hi hq
  have hh := Jump.test_generator (J := W.pair) (g := product f f) (f := pairSum ψ) hi
  refine hq.trans ((congrArg (fun x : ℝ => 1/2 * x) hh.symm).trans ?_)
  refine Eq.trans ?_ (pairReference_integral hf (cutVariation b γ ε ψ)).symm
  dsimp only [W]
  simp_rw [cutVariation_generator he hγ hc,mul_left_comm (product f f _) (1/2:ℝ),
    integral_const_mul]

end Packets

end FengWangKac.Boltzmann
