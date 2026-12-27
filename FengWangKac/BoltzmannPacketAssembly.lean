import FengWangKac.BoltzmannPacketLaw

/-! # A decomposition with a Gaussian remainder near the origin -/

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
variable {N j₁ m₁ : ℕ} {w₀ f₁ f₂ f₃ : ℝ → Velocity → ℝ} {P₀ P₃ : ℝ → Velocity → E}
variable {x₃ : Velocity} {b₀' : ℝ}
variable {Λ Λ₁ Λ₂ : Measure (ℝ × Velocity)} {a₁ : ℝ × Velocity}

structure Assembly (μ ν : Measure Velocity) (B ε C : ℝ) : Prop where
  width : 1 ≤ B
  coefficient : 0 < ε
  constant : 0 ≤ C
  finite : IsFiniteMeasure ν
  tail : ∀ D : ℝ, 0 ≤ D → ∀ S : Set Velocity, MeasurableSet S →
    (∀ v ∈ S, D ≤ ‖v‖) → ν.real S ≤ C*exp (-(B/4)*D^2)
  law : μ = ν + sequenceLaw B ε

theorem Components.assembly (h : Components B f) (hB : 1 ≤ B) :
    ∃ ν ε C, Assembly (velocityLaw f) ν B ε C := by
  obtain ⟨g,ε,C,hε,hC,hg,hp,hu,hf⟩ := h
  have hb : 0 < B := zero_lt_one.trans_le hB
  have hi : Integrable g :=
    ((gaussian_integrable_velocity (by positivity : 0 < B/2)).const_mul C).mono'
      hg.aestronglyMeasurable (ae_of_all _ fun v => by rw [Real.norm_of_nonneg (hp v)]; exact hu v)
  let G := bell C (B/4)
  have hG : Integrable G := (gaussian_integrable_velocity (by positivity : 0 < B/4)).const_mul C
  have hn (v : Velocity) : 0 ≤ G v := mul_nonneg hC.le (exp_pos _).le
  refine ⟨velocityLaw g,ε,∫ v, G v,hB,hε,integral_nonneg hn,density_finite hi hp,?_,
    law_split hB hε hg.measurable hp hf⟩
  intro D hd S hm hs
  let t := exp (-(B/4)*D^2)
  have he : ∀ v ∈ S, g v ≤ G v * t := by
    intro v hv
    refine (hu v).trans ?_
    unfold G bell t
    rw [mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_left _ hC.le
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd (hs v hv) 2) hb.le]
  rw [density_real hi hp hm,← integral_mul_const]
  exact (setIntegral_mono_on hi.integrableOn (hG.mul_const t).integrableOn hm he).trans
    (setIntegral_le_integral (hG.mul_const t) (ae_of_all _ fun v =>
      mul_nonneg (hn v) (exp_pos _).le))

theorem Assembly.sequence_le (h : Assembly μ ν B ε C) : sequenceLaw B ε ≤ μ :=
  h.law ▸ le_add_of_nonneg_left (Measure.zero_le _)

theorem Assembly.ring_le (h : Assembly μ ν B ε C) (j : ℕ) :
    ringLaw B ε (scale j) ≤ μ :=
  (Measure.le_sum (fun i => ringLaw B ε (scale i)) j).trans h.sequence_le

end Packets

end FengWangKac.Boltzmann
